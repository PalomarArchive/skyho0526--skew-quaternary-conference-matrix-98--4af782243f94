module

public import Mathlib

@[expose] public section

namespace F12658i13

def QuaternaryConference (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ a, U a a = 0) ∧
  (∀ a b, a ≠ b → U a b = 1 ∨ U a b = -1 ∨ U a b = Complex.I ∨ U a b = -Complex.I) ∧
  U.transpose = -U ∧ U * U.conjTranspose = (n - 1 : ℕ) • (1 : Matrix (Fin n) (Fin n) ℂ)

def IsSign {R : Type*} [One R] [Neg R] (x : R) : Prop :=
  x = 1 ∨ x = -1

def SkewSign {ι : Type*} (S : Matrix ι ι ℝ) : Prop :=
  (∀ a, S a a = 0) ∧ (∀ a b, a ≠ b → IsSign (S a b)) ∧ S.transpose = -S

def kernelMatrix {G R : Type*} [Sub G] (f : G → R) : Matrix G G R :=
  Matrix.of fun a b => f (b - a)

open scoped BigOperators

def correlation {G R : Type*} [Fintype G] [Sub G] [AddCommMonoid R] [Mul R]
    (f : G → R) (d : G) : R :=
  ∑ t : G, f t * f (t - d)

abbrev Plane7 := ZMod 7 × ZMod 7

def lineVector7 (j : Fin 8) : Plane7 :=
  if j = 7 then (0, 1) else (1, (j.val : ZMod 7))

def lineCoordinates7 (x : Plane7) : ZMod 7 × Fin 8 :=
  if x.1 = 0 then (x.2, 7)
  else
    let slope : ZMod 7 := x.2 * x.1⁻¹
    (x.1, ⟨slope.val, (ZMod.val_lt slope).trans (by decide)⟩)

def chi7 (t : ZMod 7) : ℤ :=
  if t = 0 then 0 else if t = 1 ∨ t = 2 ∨ t = 4 then 1 else -1

/-- The columns are A, B, C, D. The rows are the eight directions in the proof. -/
def lineConstant7 (j : Fin 8) (k : Fin 4) : ℤ :=
  (![![0, 0,  1,  1], ![0, 0,  1,  1], ![0, 0,  1,  1], ![0, 0,  1,  0],
     ![0, 0,  0,  0], ![0, 0,  0,  0], ![0, 0, -1, -1], ![0, 0, -1, -1]] :
    Fin 8 → Fin 4 → ℤ) j k

def lineChiCoefficient7 (j : Fin 8) (k : Fin 4) : ℤ :=
  (![![-1, -1,  0,  0], ![ 1,  1,  0,  0], ![-1, -1,  0,  0], ![ 1, -1,  0, -1],
     ![ 1, -1, -1,  1], ![-1,  1, -1, -1], ![ 1,  1,  0,  0], ![-1, -1,  0,  0]] :
    Fin 8 → Fin 4 → ℤ) j k

def kernel7 (k : Fin 4) (x : Plane7) : ℤ :=
  if x = 0 then (![1, 1, 1, -1] : Fin 4 → ℤ) k
  else
    let (t, j) := lineCoordinates7 x
    lineConstant7 j k + lineChiCoefficient7 j k * chi7 t

noncomputable def realKernel7 (k : Fin 4) (x : Plane7) : ℝ :=
  (kernel7 k x : ℝ)

def InputSkew {G : Type*} [Sub G] [DecidableEq G] (f : Fin 4 → G → ℝ) : Prop :=
  kernelMatrix (f 0) + (kernelMatrix (f 0)).transpose = (2 : ℝ) • 1 ∧
  kernelMatrix (f 1) + (kernelMatrix (f 1)).transpose = (2 : ℝ) • 1

noncomputable def gramSum {G : Type*} [Sub G] [Fintype G]
    (f : Fin 4 → G → ℝ) : Matrix G G ℝ :=
  let A := kernelMatrix (f 0)
  let B := kernelMatrix (f 1)
  let C := kernelMatrix (f 2)
  let D := kernelMatrix (f 3)
  A * A.transpose + B * B.transpose + C * C.transpose + D * D.transpose

def reversal (G : Type*) [DecidableEq G] [Neg G] : Matrix G G ℝ :=
  Matrix.of fun a b => if a = -b then 1 else 0

noncomputable def constructionH {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : Fin 4 → G → ℝ) : Matrix (Fin 4 × G) (Fin 4 × G) ℝ :=
  let A := kernelMatrix (f 0)
  let B := kernelMatrix (f 1)
  let C := kernelMatrix (f 2)
  let D := kernelMatrix (f 3)
  let R := reversal G
  Matrix.comp (Fin 4) (Fin 4) G G ℝ
    !![ A,                  B * R,              C * R,              D * R;
       -(B * R),            A,                 -(D.transpose * R), C.transpose * R;
       -(C * R),            D.transpose * R,    A,                 -(B.transpose * R);
       -(D * R),           -(C.transpose * R),  B.transpose * R,    A]

noncomputable def constructionS {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : Fin 4 → G → ℝ) : Matrix (Fin 4 × G) (Fin 4 × G) ℝ :=
  constructionH f - 1

noncomputable def constructionJ (G : Type*) [Neg G] [DecidableEq G] :
    Matrix (Fin 4 × G) (Fin 4 × G) ℝ :=
  let R := reversal G
  Matrix.comp (Fin 4) (Fin 4) G G ℝ
    !![ 0,  R, 0,  0;
       -R,  0, 0,  0;
        0,  0, 0, -R;
        0,  0, R,  0]

def blockAt {ι G R : Type*} (M : Matrix (ι × G) (ι × G) R) (i j : ι) : Matrix G G R :=
  M.submatrix (fun a => (i, a)) (fun b => (j, b))

def negateSecondCoordinate (G : Type*) [InvolutiveNeg G] : Fin 2 × G ≃ Fin 2 × G where
  toFun a := (a.1, if a.1 = 0 then a.2 else -a.2)
  invFun a := (a.1, if a.1 = 0 then a.2 else -a.2)
  left_inv a := by
    rcases a with ⟨i, x⟩
    by_cases h : i = 0 <;> simp [h]
  right_inv a := by
    rcases a with ⟨i, x⟩
    by_cases h : i = 0 <;> simp [h]

def pairedCoordinates (G : Type*) [InvolutiveNeg G] : (Fin 2 × G) × Fin 2 ≃ Fin 4 × G :=
  (Equiv.prodAssoc (Fin 2) G (Fin 2)).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm G (Fin 2))).trans
      ((Equiv.prodCongr (Equiv.refl _) (negateSecondCoordinate G)).trans
        ((Equiv.prodAssoc (Fin 2) (Fin 2) G).symm.trans
          (Equiv.prodCongr finProdFinEquiv (Equiv.refl G)))))

def pairLabels : Fin 98 ≃ Fin 2 × Plane7 :=
  (finProdFinEquiv (m := 2) (n := 49)).symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin 2))
      ((finProdFinEquiv (m := 7) (n := 7)).symm.trans
        (Equiv.prodCongr (ZMod.finEquiv 7).toEquiv (ZMod.finEquiv 7).toEquiv)))

noncomputable def pairSign {G : Type*} (a : (Fin 2 × G) × Fin 2) : ℝ :=
  if a.1.1 = 1 ∧ a.2 = 1 then -1 else 1

noncomputable def signedReindex {ν ι : Type*} (e : ν ≃ ι) (ε : ν → ℝ)
    (X : Matrix ι ι ℝ) : Matrix ν ν ℝ :=
  Matrix.of fun a b => ε a * X (e a) (e b) * ε b

noncomputable def pairedMatrix {ν G : Type*} [InvolutiveNeg G] (e : ν ≃ Fin 2 × G)
    (X : Matrix (Fin 4 × G) (Fin 4 × G) ℝ) : Matrix (ν × Fin 2) (ν × Fin 2) ℝ :=
  let labels := Equiv.prodCongr e (Equiv.refl (Fin 2))
  signedReindex (labels.trans (pairedCoordinates G)) (fun a => pairSign (labels a)) X

noncomputable def pairJ0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

open scoped Kronecker

noncomputable def pairK (ν : Type*) [DecidableEq ν] : Matrix (ν × Fin 2) (ν × Fin 2) ℝ :=
  (1 : Matrix ν ν ℝ) ⊗ₖ pairJ0

noncomputable def removePairing {ν : Type*} [DecidableEq ν]
    (S : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) : Matrix (ν × Fin 2) (ν × Fin 2) ℝ :=
  S - pairK ν

def PairBlockShape {ν : Type*} (T : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) : Prop :=
  ∀ a b : ν,
    T (a, 1) (b, 0) = T (a, 0) (b, 1) ∧ T (a, 1) (b, 1) = -T (a, 0) (b, 0)

noncomputable def pairPartReal {ν : Type*} (T : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) :
    Matrix ν ν ℝ :=
  Matrix.of fun a b => (T (a, 0) (b, 0) + T (a, 0) (b, 1)) / 2

noncomputable def pairPartImag {ν : Type*} (T : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) :
    Matrix ν ν ℝ :=
  Matrix.of fun a b => (T (a, 0) (b, 0) - T (a, 0) (b, 1)) / 2

def complexFromParts {ν : Type*} (P Q : Matrix ν ν ℝ) : Matrix ν ν ℂ :=
  Matrix.of fun a b => ⟨P a b, Q a b⟩

noncomputable def decodeComplex {ν : Type*} (T : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) :
    Matrix ν ν ℂ :=
  complexFromParts (pairPartReal T) (pairPartImag T)

noncomputable def twoBlockL : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 1, -1]

noncomputable def twoBlockN : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -1; -1, -1]

end F12658i13
