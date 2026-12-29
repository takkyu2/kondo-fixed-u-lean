module

public import Kondo.PauliRule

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
  {C U R : GridR m n} {V P Q : GridV m n}
  {D : Cube m → Cube m → ℝ}

open Kondo.Gas

variable {L : List (MeshBox m n)}

theorem March.below (h : March E dt T q δ g u s V R) : s ≤ 1/2^16 := by
  apply h.steps (fun t _ _ => t ≤ 1/2^16)
  · exact fun _ _ _ => le_rfl
  intro t W H P Q hv _ _
  exact div_le_div_of_nonneg_right hv.1.1.unit (by positivity)

theorem March.pauli (h : March E dt T q δ g u s V R) (z : Detailed E n dt T)
    (hc : 16 ≤ q*s) (hL : Surface L) :
    ∃ O : MeshBox m n → Dir → GridObs m n,
      (∀ x a, PairEstimate q s a (O x a)) ∧
      ∀ φ, SlotRule (profile L dt g u φ (start E n dt T) R (stage E n dt T s)) O dt g φ := by
  choose Z hz hw using fun x a => h.moving_pair z x a hc
  have hv := h.feed.1.1
  refine ⟨fun x a => projectedPair a (Z x a),
    fun x a => pair_estimate hv.account hv.scale (h.below.trans_lt (by norm_num)) hc a (hz x a),?_⟩
  intro φ
  refine profile_slot (packet_flip _ _) (packet_flip _ _) hL ?_
  intro x a f
  have he := effective_seed (packet_flip dt (centered E n dt T)) hL dt g u φ f
  rw [identityRow_unique _ _ (inferInstanceAs (DecidableEq (Place m n)))] at he
  exact (hw x a _ he).2.projected

theorem March.profile (h : March E dt T q δ g u s V R) (z : Detailed E n dt T)
    (hL : Surface L) (φ : MeshBox m n → ℝ) (f : Obs (MeshBox m n)) :
    Law dt (stage E n dt T s) id V
      (history (Reduction.profile L dt g u φ (start E n dt T) R (stage E n dt T s)) f) := by
  rw [profile_at]
  exact (h.seed z hL _ _).law ⟨packet_flip _ _,fun _ _ => rfl⟩

theorem profile_nil {X : Type} [Fintype X] (F R K : Gas.Field X → Gas.Field X → ℝ)
    (L : List X) (dt g u : ℝ) (φ : X → ℝ) (f : Obs X) :
    profile L dt g u φ F R K f [] = expand id L dt g u φ F f [] := by
  change history (profile L dt g u φ F R K) f [] [] = _
  rw [profile_at,unfold_empty,seed_pf,attach_nil]

end Reduction

end Kondo
