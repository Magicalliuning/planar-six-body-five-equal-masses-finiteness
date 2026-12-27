"""Optional second worker. Publish complete residues at the opposite end
of a running batch. The ordered worker checks and records every file again.
"""
import c_eval
from c_modscan import enable_grid
from ccrt import *
def reverse(lab,stopat):
 enable_grid()
 dest=Path('crt'+lab)
 F,G,md=cfg(lab,3)
 assert md==json.loads((dest/'params.json').read_text())
 lo,hi,ps=md['lo'],md['hi'],md['primes']
 start=time.monotonic();n=0
 for i in range(len(ps)-1,stopat-1,-1):
  t=guard()
  if os.environ.get('SPRINT_DEADLINE')=='1' and t>='2026-12-27T07:30:00':break
  k=len((dest/'hashes.txt').read_text().splitlines())
  if i<k+16:break
  p=ps[i];f=dest/f'raw/{p}.bin'
  if f.exists():continue
  a=do(lab,F,G,p,lo,hi,n<1)
  z=quick(lab,F,G,p,lo,a)
  q=dest/f'part.{p}.{os.getpid()}'
  a.tofile(q)
  try:os.link(q,f)
  except FileExistsError:assert digest(q)==digest(f)
  q.unlink() # Only our own temporary link.
  n+=1
  if n<4 or n%10==0:print(guard(),lab,i,p,'added',n,'front',k,'elapsed',time.monotonic()-start,flush=True)
 print(guard(),'complete tail',lab,n,flush=True)
if __name__=='__main__':reverse(sys.argv[1],int(sys.argv[2]))
