import csv,time,statistics
from displacement import Action, DisplacementAction, f, arb

def ms(fn,reps=7):
    samples=[]
    for _ in range(reps):
        t=time.perf_counter()
        fn()
        samples.append(1000*(time.perf_counter()-t))
    return statistics.median(samples)

with open("benchmark.csv","w") as out:
    w=csv.writer(out,lineterminator="\n")
    w.writerow("n m old_slots displacement_slots triangle_slots old_ms displacement_ms core_ms".split())
    for n,m in [(16,0),(16,4),(16,8),(31,0),(31,4),(31,8),(31,12),(31,15),(31,24),(31,30)]:
        old=Action(f.full,n,m,35)
        new=DisplacementAction(old)
        k=n-m
        x=[arb((-1)**i*(i+1)) for i in range(k)]
        assert all(a.overlaps(b) for a,b in zip(old.apply(x),new.apply(x)))
        w.writerow([n,m,5*n-1+3*m,new.slots(),k*(k+1)//2,*[f"{t:.5f}" for t in (ms(lambda:old.apply(x)),ms(lambda:new.apply(x)),ms(lambda:new.core(x)))]])
        out.flush()
