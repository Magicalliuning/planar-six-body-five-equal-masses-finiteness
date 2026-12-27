"""Summarize the binary certificates using the Python standard library.
Use at the flat computation directory, or pass the package's cert directory.
All polynomial degrees here refer to the binary itself; 'shift' restores
the previously removed t or b power for a raw determinant component.
"""
from pathlib import Path
import hashlib,json,sys,struct,math
def digest(f):
 with f.open('rb') as fp:return hashlib.file_digest(fp,'sha256').hexdigest()
def rows(d,labels):
 def item(path,shift=0,want=None):
  f=d/path
  h=digest(f)
  if want:assert h==want
  high=0;lo=None
  with f.open('rb')as fp:
   size,n=struct.unpack('<QQ',fp.read(16))
   assert size>0 and n>0 and f.stat().st_size==16+size*n
   for i in range(n):
    c=int.from_bytes(fp.read(size),'little',signed=True)
    if c and lo is None:lo=i
    high=max(high,c.bit_length())
  assert c and lo is not None
  out=[str(x)for x in ('cert/'+str(path),shift,lo,n-1,high,lo+shift,n-1+shift,h)]
  print('\t'.join(out))
  return n-1,lo,high
 for lab in labels:
  root=Path('crt'+lab)
  md=json.loads((d/root/'params.json').read_text())
  a=json.loads((d/root/'audit.json').read_text())
  assert math.prod(md['primes'])==int(md['modulus_hex'],16)
  if lab.startswith('C'):
   lo=md['lo']
   for i in range(3):
    x,y,z=item(root/f'bounded_{i}.bin',lo,a['sha256'][i])
    assert (x+lo,y+lo,z)==(a['degree'][i],a['low'][i],a['height'][i])
   b=json.loads((d/root/'norm.json').read_text())
   assert int(b['identity_bound_hex'],16)<2**b['radix_bits']
   for name,key in [('common','common_degree'),('remaining','den_degree'),('quotient','quotient_degree')]:
    assert item(root/(name+'.bin'),0,b['sha256'][name])[0]==b[key]
   assert b['full_degree']==3*b['common_degree']+b['den_degree']+b['quotient_degree']
  else:
   lo=md['bd'][0]
   x,y,z=item(root/'bounded.bin',lo,a['sha256_polynomial'])
   assert (x+lo,y+lo,z)==(a['true_degree'],a['true_low'],a['height_bits'])
   if lab=='7':assert item(root/'quotient.bin')[0]+2513==x
 if 'B1' in labels:
  deg=0
  for e in (1,12,21,102,324):deg+=e*item(Path(f'b_part{e}.bin'))[0]
  assert deg==1054
if __name__=='__main__':
 assert __debug__
 print('path\tshift\tord0\tdegree\theight_bits\trestored_ord0\trestored_degree\tsha256')
 rows(Path(sys.argv[1]) if len(sys.argv)>1 else Path('.'),sys.argv[2:]or ['7','B1','B2','B3','C2','C4a','C4b'])
