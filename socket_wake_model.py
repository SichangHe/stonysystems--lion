# Every interleaving (sequentially consistent) of one direction of a socket.
import sys
from collections import deque
def run(N, WR, CLOSE, mut=None, short=True):
  # global: data, eof, pend(epoll edge), pendclose, writes left, count,R,C, stored, lists(frozenset), wakes(frozenset), rpc, rarg, w=( (pc,seen_count,seen_ready),..)
  init=(0,0,0,WR,0,1,0,0,frozenset(),frozenset(),0,frozenset(),tuple(('run',0,0) for _ in range(N)))
  seen={init};q=deque([init]);bad=0;ends=0
  def succ(s):
    data,eof,pend,wl,cnt,R,C,st,li,wk,rpc,ra,w=s
    G=lambda **k:tuple({**dict(data=data,eof=eof,pend=pend,wl=wl,cnt=cnt,R=R,C=C,st=st,li=li,wk=wk,rpc=rpc,ra=ra,w=w),**k}.values())
    if wl: yield G(data=min(data+1,2),pend=max(pend,1),wl=wl-1)
    elif CLOSE and not eof: yield G(eof=1,pend=2)
    # reactor
    first,second=('or','add') if mut=='order' else ('add','or')
    def rs(op,nxt):
      return G(cnt=cnt+1,rpc=nxt) if op=='add' else G(R=1,C=C or int(1 in ra),rpc=nxt)
    if rpc==0 and pend: yield G(pend=0,rpc=1,ra=frozenset([eof]))
    elif rpc==1: yield rs(first,2)
    elif rpc==2: yield rs(second,3)
    elif rpc==3: yield G(rpc=4 if st else 0,ra=frozenset())
    elif rpc==4: yield G(rpc=5,ra=li,li=frozenset())
    elif rpc==5:
      if not ra: yield G(rpc=0)
      for x in ra: yield G(ra=ra-{x},wk=wk|{x})
    for i,(pc,sc,sr) in enumerate(w):
      W=lambda *t:w[:i]+(t,)+w[i+1:]
      if pc=='sleep':
        if i in wk: yield G(wk=wk-{i},w=W('run',0,0))
      elif pc=='run': yield G(w=W('op' if R or C else 'add',cnt,0))
      elif pc=='op':
        if data: yield G(data=0,w=W('clr1' if short else 'run',sc,0))   # short read, then clear
        elif eof: yield G(w=W('done',0,0))
        else: yield G(w=W('clr2',sc,0))
      elif pc in('clr1','clr2'):
        yield G(R=R if (cnt!=sc and mut!='clear') else 0,w=W('run' if pc=='clr1' else 'add',0,0))
      elif pc=='add': yield G(li=li|{i},w=W('store',0,0))
      elif pc=='store': yield G(st=1,w=W('sleep' if mut=='look' else 'look',0,0))
      elif pc=='look': yield G(w=W('take' if R or C else 'sleep',0,0))
      elif pc=='take': yield G(li=frozenset(),wk=wk|li,w=W('sleep',0,0))
  while q:
    s=q.popleft();n=list(succ(s))
    if not n:
      ends+=1
      if s[0] or (CLOSE and any(x[0]!='done' for x in s[-1])): bad+=1
    for t in n:
      if t not in seen: seen.add(t);q.append(t)
  return len(seen),ends,bad
for m in (None,'clear','look','order'):
  for a in ((1,3,0),(2,2,0),(1,2,1),(2,2,1)):
    for sh in (True,False): print(m or 'fix','waiters,writes,close',a,'short-clear',sh,'states,ends,lost',run(*a,m,sh),flush=True)
