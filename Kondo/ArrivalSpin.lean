module

public import Kondo.ArrivalDual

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

variable {F f : Obs (MeshBox m n)} {σ : Spins (Prod.snd : MeshBox m n → Cube m)}
  {L : List (MeshBox m n)} {S : Finset (Cube m)} {φ : MeshBox m n → ℝ}
  {η b β : ℝ} {O : MeshBox m n → Dir → GridObs m n}
  {A : Bool → SpinState (MeshBox m n)} {ξ : Bool → MeshBox m n → ℝ}

theorem AtScale.spin (h : AtScale V dt q δ s) (z : Detailed E n dt T)
    (hr : SpinRates Prod.snd O dt β g b q s) (ht : EndScale q δ s T)
    (H : SpinResponse Prod.snd A O dt g b ξ)
    (hl : ∀ y, Law dt (stage E n dt T s) id V (history (A y) F))
    (hf : Gas.Good σ ∅ F) (h₀ : F (blank _ Mark) = 1) (h1 : ∀ y, |A y F []| ≤ 1)
    (hg : Gas.Good σ S f) (y : Bool) : |A y f []| ≤ vol S := by
  obtain ⟨c,hc'⟩ := hr.cost
  refine H.test hr hf h₀ ?_ hg y
  exact h.control z hc'.discount ht hl h1
    (fun Λ hΛ => H.dual hr hc' hf h₀ Λ hΛ)

theorem mesh_slot_time (z : Detailed E n dt T) (i : Cube m) :
    ∑ _x ∈ slots (Prod.snd : MeshBox m n → Cube m) i, dt = 1/T := by
  rw [slots,sum_filter]
  rw [Fintype.sum_prod_type]
  refine Eq.trans (show _ = ∑ _x : Fin n, dt from sum_congr rfl ?_) (by simpa using z.exact_dt)
  intro x _
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hn
  simp [hn]

end Reduction

end Kondo
