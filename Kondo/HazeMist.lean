module

public import Kondo.HazeLight

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas

variable {I V : Type} [Fintype I] [Fintype V] {A B Z : Matrix I I ℝ}
  {a b c d e dt s t T : ℝ} {m n : ℕ} {E : Levels (oneBody (cubeJ m))}

variable {q δ g u : ℝ} {W : GridV m n} {R : GridR m n}

abbrev Film (m n : ℕ) := Matrix (MeshBox m n) (MeshBox m n) ℝ

def Track (E : Levels (oneBody (cubeJ m))) (dt T : ℝ) (R : GridR m n) :=
  ∃ P : Film m n, R = conduit P ∧ schur P ≤ 1 ∧
    ∀ s, 0 < s → Commute (Matrix.of (stage E n dt T s)) (conduit P)

theorem track_one (h : Detailed E n dt T) : Track (n:=n) E dt T (identityRow _) := by
  let _ : NeZero n := ⟨h.npos.ne'⟩
  refine ⟨1,?_,schur_one.le,?_⟩
  · rw [conduit_id]
    funext i j
    exact Matrix.one_apply.symm
  intro s _
  rw [conduit_id]
  exact Commute.one_right _

theorem track_mul (h : Detailed E n dt T) (ht : 0 < t) (hr : Track E dt T R) :
    Track E dt T (mult R (shutter m n dt t)) := by
  obtain ⟨P,rfl,hp,hc⟩ := hr
  refine ⟨P * screen (omega m n dt) t,?_,
    (schur_prod hp (h.slice ht).2.1).trans_eq (one_mul _),?_⟩
  · rw [conduit_mul]
    rfl
  intro s hs
  rw [conduit_mul]
  exact (hc s hs).mul_right (pass_stage h hs ht)

theorem march_track (h : Detailed E n dt T) (r : March E dt T q δ g u s W R) :
    Track E dt T R :=
  r.steps (fun _ _ L => Track E dt T L) (fun _ _ _ => track_one h)
    (fun _ _ _ _ _ f _ ih => track_mul h f.1.1.scale ih)

end Chrono

end Reduction

end Kondo
