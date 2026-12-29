module

public import Kondo.ArrivalNormalize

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

theorem price_small (hg : 0 < g) (hs : 0 < s) (hT : 0 < T)
    (hx : 2^30*g ≤ s) (ht : 2^23*g*s ≤ T) :
    1/T * (g^3 + 3*g*(2^15*s^2)) ≤ s/32 := by
  have hgs : g ≤ s := by linarith
  have h₁ : g^3 ≤ g*s^2 := by rw [pow_succ' g 2]; gcongr
  rw [one_div,inv_mul_le_iff₀ hT]
  linarith only [h₁,
    mul_le_mul_of_nonneg_right ht hs.le,mul_pos hg (sq_pos_of_pos hs)]

theorem cost_small (hg : 0 < g) (hT : 0 < T) (hq : 0 < q)
    (ht : 2^29*g/q ≤ T) :
    1/T * (3*g*(2^22/q)) ≤ 1/32 := by
  rw [one_div,inv_mul_le_iff₀ hT]
  field_simp at ht ⊢
  linarith only [hg,ht]

theorem March.rates (h : March E dt T q δ g u s V R) (z : Detailed E n dt T)
    (hg : 0 < g) (hc : 16 ≤ q*s) (ht : 2^29*g/q ≤ T) (hL : Surface L)
    (hb : 0 < b) (hprice : 1/T * (b + 3*g*(2^15*spinScale q s^2)) ≤ spinScale q s/32) :
    ∃ O : MeshBox m n → Dir → GridObs m n,
      SpinRates Prod.snd O dt (1/T) g b q s ∧
      ∀ φ, SlotRule (Reduction.profile L dt g u φ (start E n dt T) R (stage E n dt T s)) O dt g φ := by
  obtain ⟨O,ho,he⟩ := h.pauli z hc hL
  have hv := h.feed.1.1
  exact ⟨O,⟨z.step,hg,hv.account,hv.scale,hv.unit,hb.le,mesh_slot_time z,
    hprice,cost_small hg z.temp hv.account ht,ho⟩,he⟩

end Reduction

end Kondo
