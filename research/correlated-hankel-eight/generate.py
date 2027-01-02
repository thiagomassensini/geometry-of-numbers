from pathlib import Path
src=(Path(__file__).resolve().parent.parent/'ridge-occupation-seven/generate_witnesses.py').read_text()
# reuse exact integer interval tools, with larger coefficient set
s=src[src.index('from fractions'):src.index('t26=')]
s=s.replace("assert len(raw)==15","assert len(raw)==18")
exec(s)
out=Path(__file__).resolve().parent
t28,t30,t32=raw[-3:]
B=raw[:-3]+[div(neg(add(mul(rat(3480),t28),neg(t30))),rat(4*math.factorial(30))),div(add(mul(rat(3968),t30),neg(t32)),rat(4*math.factorial(32)))]
assert len(B)==17
C=[F(a+b,2*S) for a,b in B]; E=[add(b,neg(rat(c))) for b,c in zip(B,C)]
H=[];D=[];L=[];R=[];M=[]
for n in range(16):
 H.append((-(n+1)*C[n+1]-sum(H[k]*C[n-k] for k in range(n)))/C[0])
 D.append([(-(n+1)*(j==n+1)-sum(D[k][j]*C[n-k] for k in range(n))-sum(H[k]*(j==n-k) for k in range(n+1)))/C[0] for j in range(17)])
 L.append(isum(mul(rat(D[n][j]),E[j]) for j in range(17)))
 R.append(pad(div(neg(add(isum(mul(R[k],B[n-k]) for k in range(n)),isum(mul(L[k],E[n-k]) for k in range(n+1)))),B[0]),10**6))
 M.append(pad(add(add(rat(H[n]),L[n]),R[n]),10**8))
src='''import EightTheta
namespace CarryEighth
open CarryIntegralCertificate CarrySelfAdjointOperator
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

def thetaThirtyBox : Box := '''+bf(t30)+'''
def thetaThirtyTwoBox : Box := '''+bf(t32)+'''
theorem thetaThirty_check : (tabledFullThetaMomentBox 30).contained thetaThirtyBox = true := by decide +kernel
theorem thetaThirtyTwo_check : (tabledFullThetaMomentBox 32).contained thetaThirtyTwoBox = true := by decide +kernel
theorem mem_thetaThirtyBox : thetaThirtyBox.Mem (completedNativeThetaTailMoment 30) :=
  mem_of_contained (mem_tabledTheta_upto_thirtyTwo 30 (by omega)) thetaThirty_check
theorem mem_thetaThirtyTwoBox : thetaThirtyTwoBox.Mem (completedNativeThetaTailMoment 32) :=
  mem_of_contained mem_tabledTheta_32 thetaThirtyTwo_check

def rawC15 : Box := (((Box.point 3480).mul CarrySeventhOddCentered.thetaTwentyEightBox).add thetaThirtyBox.neg).neg.div
    (Box.point (4*(Nat.factorial 30:ℤ)))
def rawC16 : Box := (((Box.point 3968).mul thetaThirtyBox).add thetaThirtyTwoBox.neg).div
    (Box.point (4*(Nat.factorial 32:ℤ)))

theorem source_c15 : completedNativeRealEvenCharacteristicCoefficient 15 =
    -(3480*completedNativeThetaTailMoment 28-completedNativeThetaTailMoment 30)/(4*(Nat.factorial 30:ℝ)) := by
  change completedNativeRealEvenCharacteristicCoefficient (14+1) = _
  rw [CarryThetaPattern.sourceCoefficient_theta, CarryThetaPattern.sourceThetaIntegral_moments]
  norm_num
theorem source_c16 : completedNativeRealEvenCharacteristicCoefficient 16 =
    (3968*completedNativeThetaTailMoment 30-completedNativeThetaTailMoment 32)/(4*(Nat.factorial 32:ℝ)) := by
  change completedNativeRealEvenCharacteristicCoefficient (15+1) = _
  rw [CarryThetaPattern.sourceCoefficient_theta, CarryThetaPattern.sourceThetaIntegral_moments]
  norm_num
theorem mem_rawC15 : rawC15.Mem (completedNativeRealEvenCharacteristicCoefficient 15) := by
  rw [source_c15]
  have hx := mem_div (mem_neg (mem_add (mem_mul (mem_point 3480) CarrySeventhOddCentered.mem_thetaTwentyEightBox)
    (mem_neg mem_thetaThirtyBox))) (mem_point (4*(Nat.factorial 30:ℤ)))
  simpa only [rawC15,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.reduceMul,sub_eq_add_neg] using hx
theorem mem_rawC16 : rawC16.Mem (completedNativeRealEvenCharacteristicCoefficient 16) := by
  rw [source_c16]
  have hx := mem_div (mem_add (mem_mul (mem_point 3968) mem_thetaThirtyBox)
    (mem_neg mem_thetaThirtyTwoBox)) (mem_point (4*(Nat.factorial 32:ℤ)))
  simpa only [rawC16,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.reduceMul,sub_eq_add_neg] using hx

def c15Box : Box := '''+bf(B[15])+'''
def c16Box : Box := '''+bf(B[16])+'''
theorem c15_check : rawC15.contained c15Box = true := by decide +kernel
theorem c16_check : rawC16.contained c16Box = true := by decide +kernel
def coefficientBox (j : ℕ) : Box :=
  if j=15 then c15Box else if j=16 then c16Box else CarrySeventhOddCentered.coefficientBox j
theorem mem_coefficientBox (j : ℕ) :
    (coefficientBox j).Mem (completedNativeRealEvenCharacteristicCoefficient j) := by
  unfold coefficientBox
  split_ifs with h1 h2
  · subst j; exact mem_of_contained mem_rawC15 c15_check
  · subst j; exact mem_of_contained mem_rawC16 c16_check
  · exact CarrySeventhOddCentered.mem_coefficientBox j
end CarryEighth
'''
(out/'EightSource.lean').write_text(src)
def template(f):return (out.parent/'ridge-occupation-seven'/f).read_text().replace('CarrySeventhOddCentered','CarryEighth')
def dims(s):return re.sub(r'\b(14|15)\b',lambda m:str(int(m[0])+2),s)
s=dims(template('OddSevenReference.lean')).replace('import OddSevenSource','import EightSource')
s=re.sub(r'^def referenceCoefficients.*$',lambda _: 'def referenceCoefficients : Fin 17 → ℚ := '+vec(C,fmt),s,flags=re.M)
s=re.sub(r'^def referenceMoments.*$',lambda _: 'def referenceMoments : Fin 16 → ℚ := '+vec(H,fmt),s,flags=re.M)
a=s.index('def derivativeCoefficients');b=s.index('\ndef refC',a)
s=s[:a]+'def derivativeCoefficients : Fin 16 → Fin 17 → ℚ := '+mat(D,fmt)+'\n'+s[b:]
(out/'EightReference.lean').write_text(s)
s=dims(template('OddSevenEvaluation.lean')).replace('import OddSevenReference','import EightReference')
a=s.index('def nonlinearRemainderTable');b=s.index('\ndef nonlinearRemainderBox',a)
s=s[:a]+'def nonlinearRemainderTable : Fin 16 → Box := '+vec(R,bf)+'\n'+s[b:]
(out/'EightEvaluation.lean').write_text(s)
# Read the already certified trial bases, retaining their entire leading blocks.
def old_basis(shift):
 p=out.parent/('seventh-even-centered-source/EvenTrialData.lean' if shift==0 else 'ridge-occupation-seven/OddSevenTrial.lean')
 t=p.read_text().split('def trialCoefficientData')[1].split('def trialCoefficient ')[0]
 r=[F(int(a),int(b)) for a,b in re.findall(r'\((-?\d+)\s*/\s*(\d+)\s*:\s*ℚ\)',t)]
 assert len(r)==49,(p,len(r))
 return [[r[7*a+i] for a in range(7)]+[F(0)] for i in range(7)]
PP=[];WW=[];GG=[]
for shift in (0,1):
 def inner(p,q):return sum(p[i]*q[j]*H[i+j+shift] for i in range(8) for j in range(8))
 P=old_basis(shift)
 # Solve in the full old Gram, not an assumption of exact orthogonality.
 A=[[inner(p,q) for q in P]+[inner(p,[F(int(k==7)) for k in range(8)])] for p in P]
 for k in range(7):
  pivot=A[k][k]
  A[k]=[x/pivot for x in A[k]]
  for j in range(7):
   if j!=k:
    x=A[j][k]; A[j]=[a-x*b for a,b in zip(A[j],A[k])]
 p=[F(int(k==7))-sum(A[j][-1]*P[j][k] for j in range(7)) for k in range(8)]
 scale=10**int(round(-math.log10(float(inner(p,p)))/2))
 P.append([round(x*scale*10**35)/F(10**35) for x in p])
 PP.append([list(r) for r in zip(*P)])
 W=[[[sum(P[i][a]*P[j][b] for a in range(8) for b in range(8) if a+b+shift==n) for n in range(16)] for j in range(8)] for i in range(8)]
 WW.append(W)
 G=[]
 for i in range(8):
  row=[]
  for j in range(8):
   w=W[i][j]
   r=isum(mul(rat(w[n]),rat(H[n])) for n in range(16))
   dl=[isum(mul(rat(w[n]),rat(D[n][j])) for n in range(16)) for j in range(17)]
   l=isum(mul(dl[j],E[j]) for j in range(17))
   e=isum(mul(rat(w[n]),R[n]) for n in range(16))
   row.append(pad(add(add(r,l),e),100))
  G.append(row)
 GG.append(G)
 A=G
 for k in range(8):
  print('correlated reused',shift,k,[x/S for x in A[k][k]])
  assert A[k][k][0]>0
  A=[[add(A[i][j],neg(div(mul(A[i][k],A[k][j]),A[k][k]))) for j in range(8)] for i in range(8)]
# Diagnostic for the actual hybrid certificate: old 7x7 boxes are reused,
# and only the eighth row and column are evaluated by correlated readout.
for shift,G in enumerate(GG):
 p=out.parent/('seventh-even-centered-source/EvenTrialData.lean' if shift==0 else 'ridge-occupation-seven/OddSevenTrial.lean')
 t=p.read_text().split('def trialPairingTable')[1].split('def trialPairingBox')[0]
 r=[tuple(map(int,x)) for x in re.findall(r'Box\.finite\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?',t)]
 assert len(r)==49
 A=[[r[7*i+j] if i<7 and j<7 else G[min(i,j)][7] for j in range(8)] for i in range(8)]
 for k in range(8):
  print('hybrid',shift,k,[x/S for x in A[k][k]])
  assert A[k][k][0]>0
  A=[[add(A[i][j],neg(div(mul(A[i][k],A[k][j]),A[k][k]))) for j in range(8)] for i in range(8)]
# Controlled comparison: the SAME trial basis and old prefix, but
# the new row is now enclosed by independently boxed moments.
for shift in range(2):
 p=out.parent/('seventh-even-centered-source/EvenTrialData.lean' if shift==0 else 'ridge-occupation-seven/OddSevenTrial.lean')
 t=p.read_text().split('def trialPairingTable')[1].split('def trialPairingBox')[0]
 r=[tuple(map(int,x)) for x in re.findall(r'Box\.finite\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?',t)]
 def row(i):
  return pad(isum(mul(mul(rat(PP[shift][a][i]),M[a+b+shift]),rat(PP[shift][b][7])) for a in range(8) for b in range(8)),100)
 A=[[r[7*i+j] if i<7 and j<7 else row(min(i,j)) for j in range(8)] for i in range(8)]
 for k in range(7):
  A=[[add(A[i][j],neg(div(mul(A[i][k],A[k][j]),A[k][k]))) for j in range(8)] for i in range(8)]
 print('independent same basis eighth',shift,[x/S for x in A[7][7]])
t=(out/'EightTrial.lean').read_text()
t=re.sub(r'^def newColumn.*$',lambda _: 'def newColumn : Fin 2 → Fin 8 → ℚ := '+mat([[PP[s][a][7] for a in range(8)] for s in range(2)],fmt),t,flags=re.M)
t=re.sub(r'^def weightTable.*$',lambda _: 'def weightTable : Fin 2 → Fin 8 → Fin 16 → ℚ := '+vec([mat([WW[s][i][7] for i in range(8)],fmt) for s in range(2)],str),t,flags=re.M)
t=re.sub(r'^def newPairingTable.*$',lambda _: 'def newPairingTable : Fin 2 → Fin 8 → Box := '+mat([[GG[s][i][7] for i in range(8)] for s in range(2)],bf),t,flags=re.M)
(out/'EightTrial.lean').write_text(t)
