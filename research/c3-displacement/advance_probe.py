from displacement import Action, DisplacementAction, advance_action, f, arb
count=0
for s in (0,1):
    for n in (8,16,31):
        op=DisplacementAction(Action(f.full[s:],n,0,35))
        for m in range(1,n):
            op=advance_action(op)
            direct=DisplacementAction(Action(f.full[s:],n,m,35))
            x=[arb((-1)**i*(i+1)) for i in range(n-m)]
            assert all(a.overlaps(b) for a,b in zip(op.core(x),direct.core(x)))
            assert all(a.overlaps(b) for a,b in zip(op.apply(x),direct.apply(x)))
            count+=1
print("successive eliminations checked",count)
