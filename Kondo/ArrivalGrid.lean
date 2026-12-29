module

public import Kondo.ArrivalRoom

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

/-- Uniform in u on a fixed interval, independently of g. -/
structure FixedRange (g u : ℝ) : Prop where
  pos : 0 < g
  weak : g ≤ 1/2^72
  nn : 0 ≤ u
  hubbard : u ≤ 1/2^131

set_option exponentiation.threshold 650
theorem FixedRange.terminal (h : FixedRange g u) (ht : GridWarm g T)
    (z : Detailed E n dt T) :
    ∃ s q δ, ∃ V : GridV m n, ∃ R : GridR m n, March E dt T q δ g u s V R ∧
      2^30*g ≤ spinScale q s ∧ EndScale q δ s T ∧ 2^29*g/q ≤ T ∧
      2^23*g*spinScale q s ≤ T ∧ spinScale q s ≤ 2^46*g ∧ s ≤ 2^50*g ∧ g*q = 1/2^30 := by
  have hg := h.pos
  let q := 1/2^30/g
  have hq : 0 < q := by unfold q; positivity
  have hx : g*q = 1/2^30 := by unfold q; field_simp
  obtain ⟨s,V,R,hs,hs',hm⟩ := march_reach z hq (by norm_num : (0:ℝ) < 1/2^29)
    le_rfl (g:=g) (u:=u) (by rw [abs_of_pos hg,hx]; norm_num)
    (by rw [abs_of_nonneg h.nn]; exact h.hubbard.trans (by norm_num))
    (by positivity : 0 < 2^34*g) (by unfold descend; linarith only [h.weak])
  have hs₂ : s ≤ 2^50*g := by linarith only [hs']
  have ha := hm.feed.1.1.scale
  obtain ⟨hb,hc,hd⟩ := ht.cost hg ha hs₂ hm.below
  refine ⟨s,q,_,V,R,hm,?_,⟨?_,?_,hb⟩,hc,hd,?_,hs₂,hx⟩
  · refine le_trans (b:=1/q) ?_ (spinScale_field hq ?_)
    · rw [le_div_iff₀ hq]
      linarith only [hx]
    linarith only [hx,mul_le_mul_of_nonneg_right hs hq.le]
  · linarith only [hx,mul_le_mul_of_nonneg_right hs hq.le]
  · linarith only [hx,mul_le_mul_of_nonneg_right hs₂ hq.le]
  linarith only [hs₂,spinScale_cap (q:=q) ha hm.below]

theorem FixedRange.grid (h : FixedRange g u) (ht : GridWarm g T)
    (z : Detailed E n dt T) (hL : Surface L)
    (hη : 0 < η) (he : η ≤ g^3) (hp : ∀ x, |φ x| ≤ dt*η)
    (hf : Gas.Good σ ∅ F) (h₀ : F (blank _ Mark) = 1) (hS : Gas.Good σ S f)
    (ha : gridValue E L dt T g u φ F ≠ 0) (hb : gridValue E L dt T g u 0 F ≠ 0) :
    |gridValue E L dt T g u φ f / gridValue E L dt T g u φ F -
      gridValue E L dt T g u 0 f / gridValue E L dt T g u 0 F| ≤ vol S * η / g^3 := by
  obtain ⟨s,q,δ,V,R,hm,hs,hc,hT,hb₁,_⟩ := h.terminal ht z
  exact hm.response z h.pos (by linarith only [hs,h.pos]) hc hT hb₁ hL hη he hp hf h₀ hS ha hb

end Reduction

end Kondo
