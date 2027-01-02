"""Complete C3 source, then read cumulants and third determinant."""
from pathlib import Path
import sys,csv
from flint import arb,arb_series,ctx
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"c3-age"))
from rebuild import BOUNDARY,head_and_factor,material_tail,material_coefficients
ctx.prec=1800
ctx.cap=9
z=arb_series([0,1])
deep,fac=head_and_factor(1200,z)
tail,_=material_tail(1200,z,material_coefficients(500),8,wide_disk=True)
prev=[]
with open("cumulants.csv","w") as fp:
    out=csv.writer(fp,lineterminator="\n")
    out.writerow("cutoff k2 k4 k6 k8 ratio3 reserve3 delta3 ratio4 reserve4 delta4".split())
    for M in (128,512,1200):
        H,_=head_and_factor(M,z)
        edge=sum(arb(b)/729**2*(-(arb(1)/2+z)*arb(3*M+2+k).log()).exp()
                 for k,b in enumerate(BOUNDARY))
        lanes=(fac*(H-edge),fac*edge,fac*(deep-H+tail))
        A=[sum(F[2*k] for F in lanes) for k in range(5)]
        a,b,c,d,e=A
        m2=2*b/a;m4=24*c/a;m6=720*d/a;m8=40320*e/a
        k2=m2;k4=m4-3*m2*m2;k6=m6-15*m4*m2+30*m2**3
        r=3*k2*k6/(10*k4*k4)
        reserve=3*k2*k6-10*k4*k4
        D=3*a*b*d-4*a*c*c+b*b*c
        assert D>0 and k4<0 and reserve>0 and r>1
        assert (1440*D/a**3).overlaps(reserve)
        delta=D/(a*b*b)
        k8=m8-28*m6*m2-35*m4*m4+420*m4*m2*m2-630*m2**4
        r4=10*k4*k8/(21*k6*k6)
        reserve4=10*k4*k8-21*k6*k6
        D4=8*a*a*c*e-9*a*a*d*d-4*a*b*b*e+10*a*b*c*d-4*a*c**3-2*b**3*d+b*b*c*c
        assert D4>0 and r4>1
        assert (1209600*D4/a**4).overlaps(reserve4)
        vals=[k2,k4,k6,k8,r,reserve,delta,r4,reserve4,D4/(a*a*b*b)]
        assert all(all(v.overlaps(w) for v,w in zip(vals,p)) for p in prev)
        prev.append(vals)
        row=[M,*[x.str(22) for x in vals]]
        print(*row,flush=True)
        out.writerow(row)
