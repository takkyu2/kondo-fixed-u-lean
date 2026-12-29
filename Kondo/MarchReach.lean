module

public import Kondo.MarchTrace

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
  {R : Place m n → Place m n → ℝ} {w : ℝ}

theorem march_reach (z : Detailed E n dt T)
    (hq : 0 < q) (hd : 0 < δ) (hδ : δ ≤ 1/2^29)
    (hg : |g| * q ≤ δ/2) (hu : |u| ≤ δ/2^102)
    (hw : 0 < w) (hw' : w ≤ descend 1) :
    ∃ s V R, w ≤ s ∧ s < 2^16*w ∧ March (n:=n) E dt T q δ g u s V R := by
  have hx (k : ℕ) : ∀ t V R, March (n:=n) E dt T q δ g u t V R → w ≤ t → t ≤ k*w →
      ∃ s V R, w ≤ s ∧ s < 2^16*w ∧ March (n:=n) E dt T q δ g u s V R := by
    induction k with
    | zero =>
      intro t V R _ h₁ h₂
      simp only [Nat.cast_zero,zero_mul] at h₂
      linarith
    | succ k ih =>
      intro t V R h h₁ h₂
      by_cases ht : t < 2^16*w
      · exact ⟨t,V,R,h₁,ht,h⟩
      obtain ⟨X,H,h'⟩ := h.down z
      rw [Nat.cast_succ] at h₂
      exact ih _ _ _ h' (by unfold descend; linarith) (by unfold descend; nlinarith)
  obtain ⟨k,hk⟩ := exists_nat_gt (descend 1/w)
  obtain ⟨V,R,h⟩ := march_first z hq hd hδ hg hu
  exact hx k _ _ _ h hw' ((div_lt_iff₀ hw).mp hk).le

theorem identityRow_unique (I : Type) (a b : DecidableEq I) :
    @identityRow I a = @identityRow I b := by rw [Subsingleton.elim a b]

theorem March.seed (h : March E dt T q δ g u s V R)
    (z : Detailed E n dt T) {L : List (MeshBox m n)} (hL : Gas.Surface L)
    (φ : MeshBox m n → ℝ) (f : Gas.Obs (MeshBox m n)) :
    Effective (Reduction.seed L dt g u φ f) dt (start E n dt T) R (stage E n dt T s) V :=
  by
    apply h.effective z
    have he := effective_seed (packet_flip dt (centered E n dt T)) hL dt g u φ f
    rw [identityRow_unique _ _ (inferInstanceAs (DecidableEq (Place m n)))] at he
    exact he

end Reduction

end Kondo
