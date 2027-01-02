from pathlib import Path
src=(Path(__file__).resolve().parent.parent/'ridge-occupation-seven/generate_witnesses.py').read_text()
# reuse exact integer interval tools, with larger coefficient set
s=src[src.index('from fractions'):src.index('t26=')]
s=s.replace("assert len(raw)==15","assert len(raw)==20")
exec(s)
out=Path(__file__).resolve().parent
t32,t34,t36=raw[-3:]
B=raw[:-3]+[div(neg(add(mul(rat(4488),t32),neg(t34))),rat(4*math.factorial(34))),div(add(mul(rat(5040),t34),neg(t36)),rat(4*math.factorial(36)))]
assert len(B)==19
C=[F(a+b,2*S) for a,b in B]; E=[add(b,neg(rat(c))) for b,c in zip(B,C)]
H=[];D=[];L=[];R=[];M=[]
for n in range(18):
 H.append((-(n+1)*C[n+1]-sum(H[k]*C[n-k] for k in range(n)))/C[0])
 D.append([(-(n+1)*(j==n+1)-sum(D[k][j]*C[n-k] for k in range(n))-sum(H[k]*(j==n-k) for k in range(n+1)))/C[0] for j in range(19)])
 L.append(isum(mul(rat(D[n][j]),E[j]) for j in range(19)))
 R.append(pad(div(neg(add(isum(mul(R[k],B[n-k]) for k in range(n)),isum(mul(L[k],E[n-k]) for k in range(n+1)))),B[0]),0))
 M.append(pad(add(add(rat(H[n]),L[n]),R[n]),0))
src='''import NineTheta
namespace CarryNinth
open CarryIntegralCertificate CarrySelfAdjointOperator
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

def thetaThirtyFourBox : Box := '''+bf(t34)+'''
def thetaThirtySixBox : Box := '''+bf(t36)+'''
theorem thetaThirtyFour_check : (tabledFullThetaMomentBox 34).contained thetaThirtyFourBox = true := by decide +kernel
theorem thetaThirtySix_check : (tabledFullThetaMomentBox 36).contained thetaThirtySixBox = true := by decide +kernel
theorem mem_thetaThirtyFourBox : thetaThirtyFourBox.Mem (completedNativeThetaTailMoment 34) :=
  mem_of_contained (mem_tabledTheta_upto_thirtySix 34 (by omega)) thetaThirtyFour_check
theorem mem_thetaThirtySixBox : thetaThirtySixBox.Mem (completedNativeThetaTailMoment 36) :=
  mem_of_contained mem_tabledTheta_36 thetaThirtySix_check

def rawC17 : Box := (((Box.point 4488).mul CarryEighth.thetaThirtyTwoBox).add thetaThirtyFourBox.neg).neg.div
    (Box.point (4*(Nat.factorial 34:ℤ)))
def rawC18 : Box := (((Box.point 5040).mul thetaThirtyFourBox).add thetaThirtySixBox.neg).div
    (Box.point (4*(Nat.factorial 36:ℤ)))

theorem source_c17 : completedNativeRealEvenCharacteristicCoefficient 17 =
    -(4488*completedNativeThetaTailMoment 32-completedNativeThetaTailMoment 34)/(4*(Nat.factorial 34:ℝ)) := by
  change completedNativeRealEvenCharacteristicCoefficient (16+1) = _
  rw [CarryThetaPattern.sourceCoefficient_theta, CarryThetaPattern.sourceThetaIntegral_moments]
  norm_num
theorem source_c18 : completedNativeRealEvenCharacteristicCoefficient 18 =
    (5040*completedNativeThetaTailMoment 34-completedNativeThetaTailMoment 36)/(4*(Nat.factorial 36:ℝ)) := by
  change completedNativeRealEvenCharacteristicCoefficient (17+1) = _
  rw [CarryThetaPattern.sourceCoefficient_theta, CarryThetaPattern.sourceThetaIntegral_moments]
  norm_num
theorem mem_rawC17 : rawC17.Mem (completedNativeRealEvenCharacteristicCoefficient 17) := by
  rw [source_c17]
  have hx := mem_div (mem_neg (mem_add (mem_mul (mem_point 4488) CarryEighth.mem_thetaThirtyTwoBox)
    (mem_neg mem_thetaThirtyFourBox))) (mem_point (4*(Nat.factorial 34:ℤ)))
  simpa only [rawC17,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.reduceMul,sub_eq_add_neg] using hx
theorem mem_rawC18 : rawC18.Mem (completedNativeRealEvenCharacteristicCoefficient 18) := by
  rw [source_c18]
  have hx := mem_div (mem_add (mem_mul (mem_point 5040) mem_thetaThirtyFourBox)
    (mem_neg mem_thetaThirtySixBox)) (mem_point (4*(Nat.factorial 36:ℤ)))
  simpa only [rawC18,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.reduceMul,sub_eq_add_neg] using hx

def c17Box : Box := '''+bf(B[17])+'''
def c18Box : Box := '''+bf(B[18])+'''
theorem c17_check : rawC17.contained c17Box = true := by decide +kernel
theorem c18_check : rawC18.contained c18Box = true := by decide +kernel
def coefficientBox (j : ℕ) : Box :=
  if j=17 then c17Box else if j=18 then c18Box else CarryEighth.coefficientBox j
theorem mem_coefficientBox (j : ℕ) :
    (coefficientBox j).Mem (completedNativeRealEvenCharacteristicCoefficient j) := by
  unfold coefficientBox
  split_ifs with h1 h2
  · subst j; exact mem_of_contained mem_rawC17 c17_check
  · subst j; exact mem_of_contained mem_rawC18 c18_check
  · exact CarryEighth.mem_coefficientBox j
end CarryNinth
'''
(out/'NineSource.lean').write_text(src)
def template(f):return (out.parent/'ridge-occupation-seven'/f).read_text().replace('CarrySeventhOddCentered','CarryNinth')
def dims(s):return re.sub(r'\b(14|15)\b',lambda m:str(int(m[0])+4),s)
s=dims(template('OddSevenReference.lean')).replace('import OddSevenSource','import NineSource')
s=re.sub(r'^def referenceCoefficients.*$',lambda _: 'def referenceCoefficients : Fin 19 → ℚ := '+vec(C,fmt),s,flags=re.M)
s=re.sub(r'^def referenceMoments.*$',lambda _: 'def referenceMoments : Fin 18 → ℚ := '+vec(H,fmt),s,flags=re.M)
a=s.index('def derivativeCoefficients');b=s.index('\ndef refC',a)
s=s[:a]+'def derivativeCoefficients : Fin 18 → Fin 19 → ℚ := '+mat(D,fmt)+'\n'+s[b:]
(out/'NineReference.lean').write_text(s)
s=dims(template('OddSevenEvaluation.lean')).replace('import OddSevenReference','import NineReference')
a=s.index('def nonlinearRemainderTable');b=s.index('\ndef nonlinearRemainderBox',a)
s=s[:a]+'def nonlinearRemainderTable : Fin 18 → Box := '+vec(R,bf)+'\n'+s[b:]
(out/'NineEvaluation.lean').write_text(s)
# Retain the exact certified eight-column basis.
def table(p,name):
 t=p.read_text().split('def '+name)[1].split('\ndef ')[0]
 return [F(int(a),int(b)) for a,b in re.findall(r'\((-?\d+)\s*/\s*(\d+)\s*:\s*ℚ\)',t)]
def old_basis(shift):
 p=out.parent/('seventh-even-centered-source/EvenTrialData.lean' if shift==0 else 'ridge-occupation-seven/OddSevenTrial.lean')
 r=table(p,'trialCoefficientData')
 t=table(out.parent/'correlated-hankel-eight/EightTrial.lean','newColumn')
 return [[r[7*a+i] for a in range(7)]+[F(0),F(0)] for i in range(7)]+[t[8*shift:8*shift+8]+[F(0)]]
def bx(p,name):
 t=p.read_text().split('def '+name)[1].split('\ndef ')[0]
 return [tuple(map(int,x)) for x in re.findall(r'Box\.finite\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?',t)]
def magnitude(a):return max(abs(a[0]),abs(a[1]))/F(S)
PP=[];WW=[];GG=[];oldG=[];actualG=[]
for shift in (0,1):
 def inner(p,q):return sum(p[i]*q[j]*H[i+j+shift] for i in range(9) for j in range(9))
 P=old_basis(shift)
 A=[[inner(p,q) for q in P]+[inner(p,[F(int(k==8)) for k in range(9)])] for p in P]
 for k in range(8):
  pivot=A[k][k];A[k]=[x/pivot for x in A[k]]
  for j in range(8):
   if j!=k:
    x=A[j][k]; A[j]=[a-x*b for a,b in zip(A[j],A[k])]
 p=[F(int(k==8))-sum(A[j][-1]*P[j][k] for j in range(8)) for k in range(9)]
 scale=10**int(round(-math.log10(float(inner(p,p)))/2))
 pp=[round(x*scale*10**35)/F(10**35) for x in p];P.append(pp)
 PP.append(pp)
 W=[[sum(v[a]*pp[b] for a in range(9) for b in range(9) if a+b+shift==n) for n in range(18)] for v in P]
 WW.append(W)
 G=[]
 for w in W:
  ref=isum(mul(rat(w[n]),rat(H[n])) for n in range(18))
  dl=[isum(mul(rat(w[n]),rat(D[n][j])) for n in range(18)) for j in range(19)]
  l=isum(mul(dl[j],E[j]) for j in range(19))
  e=isum(mul(rat(w[n]),R[n]) for n in range(18))
  G.append(pad(add(add(ref,l),e),100))
 GG.append(G)
 old=bx(out.parent/('seventh-even-centered-source/EvenTrialData.lean' if shift==0 else 'ridge-occupation-seven/OddSevenTrial.lean'),'trialPairingTable')
 eight=bx(out.parent/'correlated-hankel-eight/EightTrial.lean','newPairingTable')[8*shift:8*shift+8]
 G8=[[old[7*i+j] if i<7 and j<7 else eight[min(i,j)] for j in range(8)] for i in range(8)]
 oldG.append(G8)
 A=[[G8[i][j] if i<8 and j<8 else G[min(i,j)] for j in range(9)] for i in range(9)]
 actualG.append(A)
 for k in range(9):
  print('pivot',shift,k,[x/S for x in A[k][k]])
  assert A[k][k][0]>0
  A=[[add(A[i][j],neg(div(mul(A[i][k],A[k][j]),A[k][k]))) for j in range(9)] for i in range(9)]
 c=F(G[-1][0],S); beta=sum(magnitude(x)**2 for x in G[:-1])
 d=F(1,10) if shift else F(38,100);r=F(1,1000);m=d+r/10
 a=[F(G8[i][i][0],S)-sum(max(magnitude(G8[i][j]),magnitude(G8[j][i])) for j in range(8) if i!=j) for i in range(8)]
 cost=sum(magnitude(G[i])**2/(a[i]-m) for i in range(8))
 print('margin',shift,float(min(a)),float(c),float(beta),'scalar ratio',float(beta/(r/90*(c-m))),'directional ratio',float(cost/(c-m)))
 assert min(a)>m and cost<=c-m
t=(out/'NineTrial.lean').read_text()
t=re.sub(r'^def newColumn.*$',lambda _: 'def newColumn : Fin 2 → Fin 9 → ℚ := '+mat(PP,fmt),t,flags=re.M)
t=re.sub(r'^def weightTable.*$',lambda _: 'def weightTable : Fin 2 → Fin 9 → Fin 18 → ℚ := '+vec([mat(w,fmt) for w in WW],str),t,flags=re.M)
t=re.sub(r'^def newPairingTable.*$',lambda _: 'def newPairingTable : Fin 2 → Fin 9 → Box := '+mat(GG,bf),t,flags=re.M)
(out/'NineTrial.lean').write_text(t)
