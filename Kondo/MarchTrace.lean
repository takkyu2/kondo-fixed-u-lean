module

public import Kondo.MarchScale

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

/-- A finite sequence of exact high-mode eliminations. The induction
principle keeps the same trajectory for all insertions and sources. -/
structure March (E : Levels (oneBody (cubeJ m))) (dt T q δ g u s : ℝ)
    (V : GridV m n) (R : GridR m n) : Prop where
  feed : Feed E dt T q δ s V
  steps : ∀ A : ℝ → GridV m n → GridR m n → Prop,
    (∀ P Q, Begin E dt T q δ g u P Q →
      A (descend 1) (push (identityRow _) Q) (identityRow _)) →
    (∀ t W H P Q, Feed E dt T q δ t W → Continue E dt T q δ t W P Q →
      A t W H → A (descend t) (push (shutter m n dt t) Q) (mult H (shutter m n dt t))) →
    A s V R

theorem march_first (z : Detailed E n dt T)
    (hq : 0 < q) (hd : 0 < δ) (hδ : δ ≤ 1/2^29)
    (hg : |g| * q ≤ δ/2) (hu : |u| ≤ δ/2^102) :
    ∃ V R, March (n:=n) E dt T q δ g u (descend 1) V R := by
  obtain ⟨P,Q,k,h⟩ := begin_flow z hq hd hδ hg hu
  exact ⟨_,_,h,fun _ a _ => a _ _ k⟩

theorem March.down (h : March E dt T q δ g u s V R) (z : Detailed E n dt T) :
    ∃ W H, March (n:=n) E dt T q δ g u (descend s) W H := by
  obtain ⟨P,Q,k,hk⟩ := continue_flow z h.feed
  exact ⟨_,_,hk,fun A a b => b _ _ _ _ _ h.feed k (h.steps A a b)⟩

theorem March.effective (h : March E dt T q δ g u s V R)
    {W : Weight (Place m n) (Marked m n)} (z : Detailed E n dt T)
    (hw : Effective W dt (start E n dt T) (identityRow _) (start E n dt T) (interaction g u)) :
    Effective W dt (start E n dt T) R (stage E n dt T s) V := by
  apply h.steps (fun t X H => Effective W dt (start E n dt T) H (stage E n dt T t) X)
  · intro P Q k
    have he := hw.pass (uv_split E n dt T (descend 1)) k.full.odd k.full.exactness
    rwa [show mult (identityRow (Place m n)) (identityRow _) = identityRow _ by
      funext i j; simp [mult,identityRow]] at he
  intro t X H P Q hx k ih
  exact ih.pass (grid_split z hx.1.1.scale (descend t)) k.full.odd k.full.exactness

end Reduction

end Kondo
