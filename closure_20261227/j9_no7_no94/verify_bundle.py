"""File-integrity checks. Run on the authorized Linux machine.
The stream mode checks a tar stream without unpacking or changing any files.
"""
from pathlib import Path,PurePosixPath
import sys,hashlib,os,tarfile,shutil
SLOT=Path('.')
IGNORE={'SHA256SUMS','codex.log','CODEX_FINAL.md','PROMPT.md'}
def safe(name):
 p=PurePosixPath(name)
 assert name and not p.is_absolute() and '..' not in p.parts and '\n' not in name
 return str(p)
def digest(f):
 with f.open('rb')as fp:return hashlib.file_digest(fp,'sha256').hexdigest()
def guard(root):
 assert __debug__ and sys.platform=='linux'
 assert root.resolve().is_relative_to(SLOT)
 assert len(os.sched_getaffinity(0))<=4 and os.nice(0)==19
 assert int(next(a.split()[1]for a in open('/proc/meminfo')if a.startswith('MemAvailable:')))>=12582912
 assert all(os.environ[x]=='1'for x in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS'])
def manifest(root):
 text={}
 for line in (root/'SHA256SUMS').read_text().splitlines():
  a,b=line.split('  ',1)
  n=safe(b);assert n not in text and len(a)==64 and int(a,16)>=0
  text[n]=a
 assert text
 return text
def paths(root):
 for p in sorted(root.rglob('*')):
  q=p.relative_to(root).as_posix()
  assert not p.is_symlink()
  if p.is_file()and q not in IGNORE and '__pycache__' not in p.parts:yield q
def stage(root):
 assert root==SLOT/'release'
 n=0;size=0
 for s in sys.stdin:
  q=safe(s.rstrip('\r\n'))
  assert q.startswith('cert/')
  f=SLOT/Path(q).relative_to('cert')
  assert f.is_file() and not f.is_symlink() and f.resolve().is_relative_to(SLOT)
  target=root/q
  assert target.resolve().is_relative_to(root)
  if target.exists():assert digest(target)==digest(f)
  else:
   target.parent.mkdir(exist_ok=True,parents=True)
   with f.open('rb')as src,target.open('xb')as out:shutil.copyfileobj(src,out,2**20)
  n+=1;size+=f.stat().st_size
 print('STAGED',n,'files',size,'bytes')
def make(root):
 assert root==SLOT/'release'
 with (root/'SHA256SUMS').open('x')as out:
  for n in paths(root):out.write(digest(root/n)+'  '+n+'\n')
 print('MANIFEST',digest(root/'SHA256SUMS'),len(manifest(root)),flush=True)
def test(root):
 md=manifest(root);size=0
 assert set(md)==set(paths(root))
 for n,h in md.items():
  assert digest(root/n)==h,n
  size+=(root/n).stat().st_size
 print('LOCAL VERIFIED',len(md),size,digest(root/'SHA256SUMS'),flush=True)
def stream(root,prefixes):
 want=manifest(root)if not prefixes else {n:digest(root/n)for n in paths(root)if any(n==k or n.startswith(k+'/')for k in prefixes)}
 assert want
 seen=set();size=0
 with tarfile.open(fileobj=sys.stdin.buffer,mode='r|',bufsize=1024*1024)as tar:
  for item in tar:
   if item.isdir():continue
   assert item.isfile()
   name=safe(item.name)
   if name=='SHA256SUMS':
    assert tar.extractfile(item).read()==(root/name).read_bytes()
    continue
   assert name in want and name not in seen,name
   seen.add(name)
   h=hashlib.sha256()
   with tar.extractfile(item)as src:
    while True:
     b=src.read(2**20)
     if not b:break
     size+=len(b);h.update(b)
   assert h.hexdigest()==want[name],name
 while sys.stdin.buffer.read(2**20):pass
 assert seen==set(want),list(set(want)-seen)[:4]
 print('STREAM VERIFIED',len(seen),'files',size,'bytes',flush=True)
if __name__=='__main__':
 root=Path(sys.argv[2]).resolve();guard(root);action=sys.argv[1]
 if action=='stream':stream(root,sys.argv[3:])
 else:{'make':make,'stage':stage,'test':test}[action](root)
