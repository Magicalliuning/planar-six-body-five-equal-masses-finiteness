"""Independent dyadic raw-box coverage and negative tests. No reliance on interval contraction."""
import json,sys,subprocess
from pathlib import Path
from flint import fmpz
from collections import Counter
P=(1000000007,1000000009)
def run(tree,exe,name):
    for p in P:assert fmpz(p).is_prime()
    s=Path(tree).read_text().splitlines()
    head,t=s[0].split()
    assert head in ('J988','J988B') and int(t) in (40,42)
    t=int(t)
    # Lift every coordinate of every cut to one integer lattice.
    scale=max([2]+[-int(row.split()[-1]) for row in s if row.startswith('M ')])
    assert 2<=scale<=250
    N=1<<scale
    it=iter(s[1:]);result=[]
    volume=lambda box:__import__('math').prod(h-l for l,h in box)
    def modvol(box,p):
        a=1
        for l,h in box:a=a*((h%p-l%p)%p)%p
        return a
    chambers=12 if head=='J988B' else 24
    for j in range(chambers):
        assert next(it)==f'C {j}'
        b=[(0,N),(0,N),(0,3*N),(0,N),(0,N//2),(3*N//4,5*N//4),(0,4*N)]
        if head=='J988B':
            # Six-dimensional volume with the fixed mass coordinate removed.
            b[4]=(N//2,N//2+1)
        count=Counter()
        mods=[0]*len(P)
        stack=[b];v=0
        while stack:
            box=stack.pop()
            tok=next(it).split()
            if tok[0]=='M':
                a,m,e=map(int,tok[1:])
                assert head!='J988B' or a!=4
                assert 0<=a<7 and 2**(t-1)<=m<2**t
                cut=m<<(scale+e)
                l,h=box[a]
                assert l<cut<h
                L=box.copy();R=box.copy()
                L[a]=(l,cut);R[a]=(cut,h)
                stack.extend((R,L))
            else:
                assert tok[0]=='L' and len(tok)==2 and 1<=int(tok[1])<=10
                count[int(tok[1])]+=1
                v+=volume(box)
                for i,p in enumerate(P):mods[i]=(mods[i]+modvol(box,p))%p
        assert v==volume(b)==(3*N**7 if head=='J988' else 6*N**6)
        for i,p in enumerate(P):assert mods[i]==modvol(b,p)==v%p
        result.append(dict(chart=j,counts=dict(count),volume=v,mods=mods))
    assert next(it,None) is None
    print(chambers,'charts, raw volume per chart',3 if head=='J988' else 6,'scale',scale,'held-out primes',P,'modular sums',mods)
    # Alter a genuine terminal lemma index, and then a cut. Both must fail exact replay.
    for typ in ['L','M']:
        tmp=Path('tmp')/(name+typ+'.tree')
        a=s.copy()
        idx=next(i for i,v in enumerate(a) if v.startswith(typ+' '))
        if typ=='L':a[idx]='L '+str(1+int(a[idx].split()[-1])%10)
        else:
            v=a[idx].split();v[-1]='0';a[idx]=' '.join(v)
        tmp.write_text('\n'.join(a)+'\n')
        r=subprocess.run([exe,'check',str(tmp)],stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
        assert r.returncode==1 and r.stderr.startswith(b'REJECT'),r
        print('tamper',typ,idx,'rejected')
    Path(f'data/{name}_coverage.json').write_text(json.dumps(dict(bits=t,scale=scale,charts=result,held=P),sort_keys=True)+'\n')
if __name__=='__main__':run(*sys.argv[1:])
