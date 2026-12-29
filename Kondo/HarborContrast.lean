module

public import Kondo.FixedCanonicalNeel

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Harbor

open Bragg Kondo.Cubic Kondo.DOS Surge Lieb

variable {g u T ε δ D : ℝ} {m : ℕ} {s : Finset (Cube m)} {c : Bool}

def profile (s : Finset (Cube m)) (i : Cube m) := Bragg.loss (wave s) i * cubeColor i

theorem size (s : Finset (Cube m)) (X : Cube m → ℝ) (he : ∀ i, |X i| ≤ ε) :
    |contrast s X| ≤ 2*ε*s.card := by
  have hx := contrast_error s (X:=X) (Y:=fun _ => 0) (ε:=ε)
    (by simpa only [sub_zero] using he)
  have hz : contrast s (fun _ => 0) = 0 := by simp [contrast,τ]
  rwa [hz,sub_zero] at hx

theorem norm (s : Finset (Cube m)) : ∑ i, profile s i^2 ≤ 2*s.card := by
  have h (i : Cube m) : |Bragg.loss (wave s) i| ≤ 1 := by
    rw [loss_eq]
    have ht : (s.card:ℝ)/(Fintype.card (Cube m):ℝ) ≤ 1 :=
      (div_le_one (volume m)).mpr (by exact_mod_cast s.card_le_univ)
    have hn : 0 ≤ (s.card:ℝ)/(Fintype.card (Cube m):ℝ) := by positivity
    split <;> rw [abs_le] <;> constructor <;> linarith
  simp only [profile,mul_pow,sq (cubeColor _),(cube_bip m).1,mul_one,
    sq (Bragg.loss _ _),Bragg.test]
  exact (le_abs_self _).trans ((size s _ h).trans_eq (by ring))

theorem moment (ω : Probe (Cube m)) (s : Finset (Cube m)) :
    ω (M (profile s)*M (profile s)) = contrast s (fun j => contrast s (column ω j)) := by
  rw [Bragg.expand,← Bragg.test]
  refine sum_congr rfl fun j _ => ?_
  rw [← Bragg.test,Finset.mul_sum]
  exact sum_congr rfl (fun i _ => by unfold column profile; ring)

theorem site {V : Type} [Fintype V] [dv : DecidableEq V] (ω : Probe V)
    (f : V → ℝ) (j : V) :
    ω (M f * atSite j locZ) = ∑ i, f i * zz ω i j := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  simp only [M,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,zz]

theorem cross (ω : Probe (Cube m)) (s : Finset (Cube m)) (j : Cube m) :
    cubeColor j * ω (M (profile s) * atSite j locZ) = contrast s (column ω j) := by
  rw [site,Finset.mul_sum,← Bragg.test]
  exact sum_congr rfl (fun i _ => by unfold column profile; ring)

end Harbor

end Kondo
