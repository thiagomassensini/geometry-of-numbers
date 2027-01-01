"""Generate rational witness tables, never trusted as proofs by Lean.
The input is the #eval output of the existing source coefficient boxes 0..13
and tabled theta moment 28; the Lean module verifies all enclosures again.
"""
from fractions import Fraction as F
from pathlib import Path
import re,sys,math
from functools import reduce
S=10**60
out=Path(__file__).resolve().parent
old=out.parent/'seventh-even-centered-source'
inp=Path(sys.argv[1]).read_text()
raw=[tuple(map(int,z)) for z in re.findall(r'Box\.finite\s+\(?(-?\d+)\)?\s+\(?(-?\d+)\)?',inp)]
assert len(raw)==15
def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[1],-a[0]
def mul(a,b):
 p=[x*y for x in a for y in b];return min(p)//S,-((-max(p))//S)
def inv(a):
 assert a[0]>0,a
 return S*S//a[1],-((-S*S)//a[0])
def div(a,b):return mul(a,inv(b))
def rat(q):q=F(q); return q.numerator*S//q.denominator,-((-q.numerator*S)//q.denominator)
def isum(z):return reduce(add,z,(0,0))
def pad(a,k):return a[0]-k,a[1]+k
def fmt(q):return f'({q.numerator}/{q.denominator}:ℚ)'
def bf(a):return f'Box.finite ({a[0]}) ({a[1]})'
def vec(xs,f):return '!['+','.join(map(f,xs))+']'
def mat(xs,f):return vec(xs,lambda r:vec(r,f))
t26=(392276362639506979694180129641929731806884269735606,392276362639511895365195295091963405955158434926666)
t28=raw[-1]
B=raw[:-1]+[div(add(mul(rat(3024),t26),neg(t28)),rat(4*math.factorial(28)))]
C=[F(a+b,2*S) for a,b in B]; E=[add(b,neg(rat(c))) for b,c in zip(B,C)]
H=[];D=[];L=[];R=[];M=[]
for n in range(14):
 H.append((-(n+1)*C[n+1]-sum(H[k]*C[n-k] for k in range(n)))/C[0])
 D.append([(-(n+1)*(j==n+1)-sum(D[k][j]*C[n-k] for k in range(n))-sum(H[k]*(j==n-k) for k in range(n+1)))/C[0] for j in range(15)])
 L.append(isum(mul(rat(D[n][j]),E[j]) for j in range(15)))
 R.append(pad(div(neg(add(isum(mul(R[k],B[n-k]) for k in range(n)),isum(mul(L[k],E[n-k]) for k in range(n+1)))),B[0]),10**6))
 M.append(pad(add(add(rat(H[n]),L[n]),R[n]),10**8))
def inner(p,q):return sum(p[i]*q[j]*H[i+j+1] for i in range(7) for j in range(7))
P=[]
for n in range(7):
 p=[F(int(k==n)) for k in range(7)]
 for q in P:
  a=inner(p,q)/inner(q,q);p=[x-a*y for x,y in zip(p,q)]
 h=inner(p,p); scale=10**int(round(-math.log10(float(h))/2))
 P.append([round(x*scale*10**35)/F(10**35) for x in p])
Q=[list(r) for r in zip(*P)]
G=[[pad(isum(mul(mul(rat(Q[a][i]),M[a+b+1]),rat(Q[b][j])) for a in range(7) for b in range(7)),100) for j in range(7)] for i in range(7)]
A=G
for k in range(7):
 print('transformed pivot',k, [x/S for x in A[k][k]])
 assert A[k][k][0]>0
 if k<6: A=[[add(A[i][j],neg(div(mul(A[i][k],A[k][j]),A[k][k]))) for j in range(7)] for i in range(7)]
def template(file):return (old/file).read_text().replace('CarrySeventhEven','CarrySeventhOddCentered')
def subst_dims(s):return re.sub(r'\b(13|14)\b',lambda m:str(int(m[0])+1),s)
src='''import K7ThetaBounds
import SourceCoefficients
namespace CarrySeventhOddCentered
open CarryIntegralCertificate CarrySelfAdjointOperator
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

def thetaTwentyEightBox : Box := '''+bf(t28)+'''
theorem thetaTwentyEight_check :
    (tabledFullThetaMomentBox 28).contained thetaTwentyEightBox = true := by
  decide +kernel
theorem mem_thetaTwentyEightBox :
    thetaTwentyEightBox.Mem (completedNativeThetaTailMoment 28) :=
  mem_of_contained CarrySeventhOddCanonical.mem_tabledTheta_28 thetaTwentyEight_check

def fourteenthCoefficientBox : Box :=
  (((Box.point 3024).mul CarrySeventhEven.thetaTwentySixBox).add thetaTwentyEightBox.neg).div
    (Box.point (4*(Nat.factorial 28:ℤ)))

theorem source_c14_theta : completedNativeRealEvenCharacteristicCoefficient 14 =
    (3024*completedNativeThetaTailMoment 26-completedNativeThetaTailMoment 28)/
      (4*(Nat.factorial 28:ℝ)) := by
  change completedNativeRealEvenCharacteristicCoefficient (13+1) = _
  rw [CarryThetaPattern.sourceCoefficient_theta,CarryThetaPattern.sourceThetaIntegral_moments]
  norm_num

theorem mem_fourteenthCoefficientBox :
    fourteenthCoefficientBox.Mem (completedNativeRealEvenCharacteristicCoefficient 14) := by
  rw [source_c14_theta]
  have hx := mem_div
    (mem_add (mem_mul (mem_point 3024) CarrySeventhEven.mem_thetaTwentySixBox)
      (mem_neg mem_thetaTwentyEightBox)) (mem_point (4*(Nat.factorial 28:ℤ)))
  simpa only [fourteenthCoefficientBox,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    Nat.reduceMul,sub_eq_add_neg] using hx

def rawCoefficientBox (j : ℕ) : Box :=
  if j=14 then fourteenthCoefficientBox else CarrySeventhEven.coefficientBox j
def coefficientTable : Fin 15 → Box := '''+vec(B,bf)+'''
def coefficientBox (j : ℕ) : Box :=
  if hj : j < 15 then coefficientTable ⟨j,hj⟩ else .all
theorem coefficient_checks : ∀ j : Fin 15,
    (rawCoefficientBox j.val).contained (coefficientBox j.val) = true := by
  decide +kernel
theorem mem_coefficientBox (j : ℕ) :
    (coefficientBox j).Mem (completedNativeRealEvenCharacteristicCoefficient j) := by
  by_cases hj : j < 15
  · apply mem_of_contained _ (coefficient_checks ⟨j,hj⟩)
    unfold rawCoefficientBox
    split_ifs with h
    · have he : j = 14 := h; subst j; exact mem_fourteenthCoefficientBox
    · exact CarrySeventhEven.mem_coefficientBox j
  · simp [coefficientBox,hj,Box.Mem]
end CarrySeventhOddCentered
'''
(out/'OddSevenSource.lean').write_text(src)
s=subst_dims(template('CenteredReferenceData.lean')).replace('import SourceCoefficients','import OddSevenSource')
# replace declarations entirely to avoid copying old rational literals
s=re.sub(r'^def referenceCoefficients.*$',lambda _: 'def referenceCoefficients : Fin 15 → ℚ := '+vec(C,fmt),s,flags=re.M)
s=re.sub(r'^def referenceMoments.*$',lambda _: 'def referenceMoments : Fin 14 → ℚ := '+vec(H,fmt),s,flags=re.M)
a=s.index('def derivativeCoefficients');b=s.index('\ndef refC',a)
s=s[:a]+'def derivativeCoefficients : Fin 14 → Fin 15 → ℚ := '+mat(D,fmt)+'\n'+s[b:]
(out/'OddSevenReference.lean').write_text(s)
s=subst_dims(template('CenteredEvaluation.lean')).replace('import CenteredReferenceData','import OddSevenReference')
a=s.index('def nonlinearRemainderTable');b=s.index('\ndef nonlinearRemainderBox',a)
s=s[:a]+'def nonlinearRemainderTable : Fin 14 → Box := '+vec(R,bf)+'\n'+s[b:]
(out/'OddSevenEvaluation.lean').write_text(s)
s=subst_dims(template('CenteredMomentBoxes.lean')).replace('import CenteredEvaluation','import OddSevenEvaluation')
a=s.index('def compactMomentTable');b=s.index('\ndef compactMomentBox',a)
s=s[:a]+'def compactMomentTable : Fin 14 → Box := '+vec(M,bf)+'\n'+s[b:]
(out/'OddSevenBoxes.lean').write_text(s)
s=template('EvenTrialData.lean').replace('import CenteredMomentBoxes','import OddSevenBoxes').replace('h (a+b)','h (a+b+1)').replace('compactMomentBox (a+b)','compactMomentBox (a+b+1)')
a=s.index('def trialCoefficientData');b=s.index('\ndef trialCoefficient',a+4)
s=s[:a]+'def trialCoefficientData : Fin 7 → Fin 7 → ℚ := '+mat(Q,fmt)+'\n'+s[b:]
a=s.index('def trialPairingTable');b=s.index('\ndef trialPairingBox',a)
s=s[:a]+'def trialPairingTable : Fin 7 → Fin 7 → Box := '+mat(G,bf)+'\n'+s[b:]
(out/'OddSevenTrial.lean').write_text(s)
s=template('EvenSeventhCertificate.lean').replace('import EvenTrialData','import OddSevenTrial\nimport K7PivotBridge').replace('h (a+b)','h (a+b+1)').replace('h (a.val+b)','h (a.val+b+1)').replace('sourceMomentMatrix h 0 7','sourceMomentMatrix h 1 7').replace(',Nat.add_zero','').replace('mem_compactMomentBox (a+b)','mem_compactMomentBox (a+b+1)')
a=s.index('theorem trial_seventh_lower_check');b=s.index('theorem trial_seven_pivots_pos',a)
s=s[:a]+s[b:]
a=s.index('theorem seventh_even_pivot_pos')
s=s[:a]+'''theorem seventh_odd_pivot_pos : 0 < sourceMomentSchur h 1 6 :=
  (sourceMomentMatrix_succ_posDef_iff h 1 6 CarrySixthOdd.odd_source_six_posDef).mp
    odd_source_seven_posDef
end
end CarrySeventhOddCentered
'''
s=s.replace('even_source_seven_posDef','odd_source_seven_posDef')
(out/'OddSevenCertificate.lean').write_text(s)
