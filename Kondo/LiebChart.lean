module

public import Kondo.LiebProduct

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Lieb

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y : Op V} {g u T a b t p q d : ℝ}

variable (L : Levels A)

def back : Op V →ₗ[ℝ] Op V :=
  (LinearMap.mulRight ℝ L.Uᵀ).comp (LinearMap.mulLeft ℝ L.U)

theorem back_eq (X : Op V) : back L X = L.U * X * L.Uᵀ := rfl

theorem rep_back (X : Op V) : L.rep (back L X) = X := by
  rw [L.rep_eq,back_eq,← Matrix.mul_assoc,← Matrix.mul_assoc,L.left,one_mul,
    Matrix.mul_assoc,L.left,mul_one]

/-- Spectral multiplier for the commutator with the Hamiltonian. -/
def paint (f : ℝ → ℝ) : Op V →ₗ[ℝ] Op V where
  toFun X := back L (Matrix.of fun i j => f (L.e i-L.e j) * L.rep X i j)
  map_add' X Y := by
    rw [← map_add]
    congr 1
    ext
    simp [mul_add]
  map_smul' t X := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    ext
    simp [mul_left_comm]

theorem paint_entry (f : ℝ → ℝ) (X : Op V) (i j : Config V) :
    L.rep (paint L f X) i j = f (L.e i-L.e j)*L.rep X i j := by
  simp only [paint,LinearMap.coe_mk,AddHom.coe_mk,rep_back,of_apply]

theorem expand (φ : Probe V) (f : ℝ → ℝ) (X : Op V) :
    φ (paint L f X) = ∑ i, ∑ j, (f (L.e i-L.e j)*L.rep X i j) *
      φ (back L (Matrix.single i j 1)) := by
  have h (M : Op V) : M = ∑ i, ∑ j, M i j • Matrix.single i j 1 := by
    ext i j
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
  change φ (back L (Matrix.of fun i j => f (L.e i-L.e j) * L.rep X i j)) = _
  rw [h (Matrix.of _)]
  simp only [map_sum,map_smul,smul_eq_mul,of_apply]

theorem energy (X : Op V) (i j : Config V) :
    L.rep (comm A X) i j = (L.e i-L.e j)*L.rep X i j := by
  rw [comm,map_sub,L.rep_mul,L.rep_mul,L.rep_self,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

/-- Real and imaginary parts of the real-time evolution, in the energy basis. -/
def waveRe (t : ℝ) := paint L fun z => Real.cos (t*z)
def waveIm (t : ℝ) := paint L fun z => Real.sin (t*z)

theorem start (X : Op V) : waveRe L 0 X = X ∧ waveIm L 0 X = 0 := by
  constructor <;> apply Slab.rep_inj L <;> ext i j <;> simp [waveRe,waveIm,paint_entry]

theorem reverse (t : ℝ) (X : Op V) :
    waveRe L (-t) X = waveRe L t X ∧ waveIm L (-t) X = -(waveIm L t X) := by
  constructor <;> apply Slab.rep_inj L <;> ext i j <;>
    simp [waveRe,waveIm,paint_entry,neg_mul]

end Lieb

end Kondo
