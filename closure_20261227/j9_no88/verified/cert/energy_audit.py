"""Independent replay variant with symbolic infinities and unbounded integers.
No finite sentinel is used in the actual propagation. Only the original
subdivision hints and the earlier Python checker's formulae are shared.
"""
from pathlib import Path
import sys,json
import energy_independent as E
import mini
class Infinity:
    __slots__=('s',)
    def __init__(self,s):self.s=s
    def __eq__(a,b):return type(b)==Infinity and a.s==b.s
    def __lt__(a,b):return a.s<(b.s if type(b)==Infinity else 0)
    def __gt__(a,b):return a.s>(b.s if type(b)==Infinity else 0)
    def __ge__(a,b):return not (a<b)
    def __le__(a,b):return not (a>b)
    def __neg__(a):return neg if a.s>0 else pos
    def __add__(a,b):
        assert type(b)==int or a==b,'opposite infinities'
        return a
    __radd__=__add__
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return (-a)+b
    def __mul__(a,b):
        assert type(b)==int and b!=0,'indeterminate product'
        return a if b>0 else -a
    __rmul__=__mul__
    def __repr__(a):return '+inf' if a.s>0 else '-inf'
pos,neg=Infinity(1),Infinity(-1)
def reject(call):
    try:call()
    except AssertionError:return
    raise AssertionError('invalid infinity arithmetic accepted')
def init(a,l=0,h=pos):
    global num,top,largest
    assert type(l)==int and l>=0,'finite lower endpoint required'
    if h is pos:top+=1
    else:
        assert type(h)==int and h>=0,'upper endpoint'
        if h.bit_length()>largest:largest=h.bit_length()
    if h<l:raise E.Empty
    a.l=l;a.h=h;num+=1
def qlo(a,b):
    assert type(a)==int and a>=0 and (b is pos or type(b)==int and b>0)
    return 0 if b is pos else (a<<E.PREC)//b
def qhi(a,b):
    assert (a is pos or type(a)==int and a>=0) and (b is pos or type(b)==int and b>=0)
    if b==0 or a is pos:return pos
    assert b is not pos
    return ((a<<E.PREC)+b-1)//b
def run(first=0,last=24):
    global num,top,largest
    num=top=largest=0
    E.PREC=128;E.N=1<<E.PREC;E.INF=pos
    E.I.__init__=init;E.qlo=qlo;E.qhi=qhi
    E.one=E.point(E.N)
    assert (E.I(0,pos)+E.one).h is pos
    assert (E.one/E.I(0,pos)).h is pos and (E.one/E.I(0,pos)).l==0
    assert (E.I(0,pos)*E.point(0)).h==0
    assert neg<-(1<<5000)<0<1<<5000<pos
    assert E.pos(5-pos-2*pos)==0 and E.addh(pos,2*pos) is pos
    reject(lambda:E.I(pos,pos));reject(lambda:E.I(0,neg))
    reject(lambda:pos+neg);reject(lambda:pos*0);reject(lambda:qlo(0,0))
    result=mini.run()
    assert json.loads(json.dumps(result))==json.loads(Path('data/mini.json').read_text())
    out={}
    for name in ('energyB','energy'):
        num=top=largest=0
        temp=str(Path('logs')/(name+'.symbolic.json'))
        E.verify('data/'+name+'.tree',temp,first,last)
        tab=json.loads(Path(temp).read_text())
        n=sum(t['raw_leaves'] for t in tab['charts'].values())
        cuts=sum(t.get('extra_cuts',0) for t in tab['charts'].values())
        if first==0 and last==24:
            assert n==(3114 if name=='energyB' else 29739)
        print('symbolic PASS',name,'intervals',num,'infinite upper endpoints attempted',top,
              'largest finite upper numerator bits',largest,'leaves',n,'extra cuts',cuts,flush=True)
        out[name]=dict(intervals=num,top=top,bits=largest,leaves=n,cuts=cuts,proof=tab)
    return out
if __name__=='__main__':
    assert __debug__
    ans=run(*map(int,sys.argv[2:]))
    Path(sys.argv[1]).write_text(json.dumps(ans,separators=(',',':'),sort_keys=True)+'\n')
