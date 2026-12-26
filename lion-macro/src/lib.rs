use proc_macro::TokenStream;
use quote::quote;
use syn::{parse_macro_input, Error, ItemFn, LitInt, LitStr, Token};
use syn::parse::{Parse, ParseStream};

/// `flavor` and `worker_threads`, as the expression that makes the builder.
struct Builder(proc_macro2::TokenStream);

impl Parse for Builder {
  /// Without arguments all runs on this thread; Tokio's `main` has one thread per CPU then.
  fn parse(input: ParseStream) -> syn::Result<Self> {
    let mut multi_thread = None;
    let mut worker_threads = None;
    while !input.is_empty() {
      let ident: syn::Ident = input.parse()?;
      input.parse::<Token![=]>()?;
      if (ident == "flavor" && multi_thread.is_some()) || (ident == "worker_threads" && worker_threads.is_some()) {
        return Err(Error::new_spanned(&ident, format!("`{ident}` is given twice")));
      }
      if ident == "flavor" {
        let flavor: LitStr = input.parse()?;
        multi_thread = Some(match flavor.value().as_str() {
          "current_thread" => false,
          "multi_thread" => true,
          other => return Err(Error::new_spanned(&flavor, format!("unknown flavor `{other}`"))),
        });
      } else if ident == "worker_threads" {
        let n_threads: LitInt = input.parse()?;
        if n_threads.base10_parse::<usize>()? == 0 {
          return Err(Error::new_spanned(&n_threads, "`worker_threads` may not be 0"));
        }
        worker_threads = Some(n_threads);
      } else {
        return Err(Error::new_spanned(&ident, format!("unknown attribute `{ident}`")));
      }
      if !input.is_empty() {
        input.parse::<Token![,]>()?;
      }
    }
    Ok(Builder(match (multi_thread, worker_threads) {
      (Some(false), Some(n)) => {
        return Err(Error::new_spanned(n, "`worker_threads` needs the `multi_thread` flavor"));
      }
      (_, Some(n)) => quote!(::lion::runtime::Builder::new_multi_thread().worker_threads(#n)),
      (Some(true), None) => quote!(::lion::runtime::Builder::new_multi_thread()),
      (_, None) => quote!(::lion::runtime::Builder::new_current_thread()),
    }))
  }
}

fn expand(name: &str, test_attr: proc_macro2::TokenStream, Builder(builder): Builder, item: ItemFn) -> TokenStream {
  let ItemFn { attrs, vis, mut sig, block } = item;
  if sig.asyncness.take().is_none() {
    let message = format!("#[lion::{name}] can only be applied to async functions");
    return Error::new_spanned(sig.fn_token, message).to_compile_error().into();
  }
  quote! {
    #test_attr
    #(#attrs)*
    #vis #sig {
      #builder.enable_all().build().unwrap().block_on(async #block)
    }
  }
  .into()
}

/// Runs the body of an `async fn` in `block_on` of a new runtime: on this thread, or with `flavor = "multi_thread"` or
/// `worker_threads = n` on several. `n` counts this thread: 3 starts two more, where Tokio starts three.
/// `lion::spawn` keeps a task on its thread. See `MultiRuntime` for tasks that outlive `block_on`.
#[proc_macro_attribute]
pub fn main(attr: TokenStream, item: TokenStream) -> TokenStream {
  let builder = parse_macro_input!(attr as Builder);
  expand("main", quote!(), builder, parse_macro_input!(item as ItemFn))
}

/// As `main`, for a test.
#[proc_macro_attribute]
pub fn test(attr: TokenStream, item: TokenStream) -> TokenStream {
  let builder = parse_macro_input!(attr as Builder);
  expand("test", quote!(#[::core::prelude::v1::test]), builder, parse_macro_input!(item as ItemFn))
}

#[cfg(test)]
mod tests {
  use super::Builder;

  #[test]
  fn arguments_choose_the_runtime() {
    let built = |args: &str| syn::parse_str::<Builder>(args).map(|b| b.0.to_string().replace(' ', ""));
    let (single, multi) = ("::lion::runtime::Builder::new_current_thread()", "::lion::runtime::Builder::new_multi_thread()");
    assert_eq!(built("").unwrap(), single);
    assert_eq!(built("flavor = \"current_thread\"").unwrap(), single);
    assert_eq!(built("flavor = \"multi_thread\"").unwrap(), multi);
    for args in ["worker_threads = 3", "flavor = \"multi_thread\", worker_threads = 3"] {
      assert_eq!(built(args).unwrap(), format!("{multi}.worker_threads(3)"));
    }
    let twice = ["flavor = \"multi_thread\", flavor = \"current_thread\"", "worker_threads = 2, worker_threads = 3"];
    let wrong = ["flavor = \"other\"", "worker_threads = 0", "flavor = \"current_thread\", worker_threads = 3", "other = 1"];
    for args in wrong.into_iter().chain(twice) {
      assert!(built(args).is_err(), "{args}");
    }
  }
}
