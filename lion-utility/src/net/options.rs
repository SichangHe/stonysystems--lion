//! Options that only `socket2` knows, for sockets of the crate's users.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

/// Of IP packets, and the network interface. For `TcpSocket` and `UdpSocket`, as in Tokio.
macro_rules! packet_options {
  ($Socket:ident) => {
    impl $Socket {
      /// The type of service of IPv4 packets.
      pub fn tos_v4(&self) -> Result<u32> {
        socket2::SockRef::from(self).tos()
      }

      pub fn set_tos_v4(&self, tos: u32) -> Result<()> {
        socket2::SockRef::from(self).set_tos(tos)
      }

      #[deprecated(note = "`tos` is now `tos_v4`, as in Tokio")]
      pub fn tos(&self) -> Result<u32> {
        self.tos_v4()
      }

      #[deprecated(note = "`set_tos` is now `set_tos_v4`, as in Tokio")]
      pub fn set_tos(&self, tos: u32) -> Result<()> {
        self.set_tos_v4(tos)
      }

      /// The traffic class of IPv6 packets.
      pub fn tclass_v6(&self) -> Result<u32> {
        socket2::SockRef::from(self).tclass_v6()
      }

      pub fn set_tclass_v6(&self, tclass: u32) -> Result<()> {
        socket2::SockRef::from(self).set_tclass_v6(tclass)
      }

      /// The network interface that this is bound to.
      pub fn device(&self) -> Result<Option<Vec<u8>>> {
        socket2::SockRef::from(self).device()
      }

      /// Only packets of this network interface; `None` for all.
      pub fn bind_device(&self, interface: Option<&[u8]>) -> Result<()> {
        socket2::SockRef::from(self).bind_device(interface)
      }
    }
  };
}
pub(crate) use packet_options;
