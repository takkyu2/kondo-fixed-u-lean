module

public import Kondo.ArrivalRates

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

def gridValue (E : Levels (oneBody (cubeJ m))) (L : List (MeshBox m n))
    (dt T g u : ℝ) (φ : MeshBox m n → ℝ) (f : Obs (MeshBox m n)) :=
  expand id L dt g u φ (start E n dt T) f []

theorem March.comparison (h : March E dt T q δ g u s V R) (z : Detailed E n dt T)
    (hg : 0 < g) (hc : EndScale q δ s T) (ht : 2^29*g/q ≤ T) (hL : Surface L)
    (hprice : 1/T * (b + 3*g*(2^15*spinScale q s^2)) ≤ spinScale q s/32)
    (hη : 0 < η) (he : η ≤ b)
    (hp : ∀ i, (∑ x ∈ slots Prod.snd i, |φ x|) ≤ ∑ _x ∈ slots (Prod.snd : MeshBox m n → Cube m) i, dt*η)
    (hf : Gas.Good σ ∅ F) (h₀ : F (blank _ Mark) = 1)
    (ha : gridValue E L dt T g u φ F ≠ 0) (hb : gridValue E L dt T g u 0 F ≠ 0) :
    ∃ A : Bool → SpinState (MeshBox m n), ∃ c : Rates (MeshBox m n) (Cube m),
      ∃ O : MeshBox m n → Dir → GridObs m n,
      SpinRates Prod.snd O dt (1/T) g b q s ∧ SpinCost Prod.snd O dt g q s c ∧
      SpinResponse Prod.snd A O dt g b (contrastField (b/η) φ) ∧ A true F [] = 1 ∧
      Majorant A σ (highPrice s) 1 1 ∧ ChargedBound A σ c (highPrice s) 1 1 ∧
      ∀ f, A false f [] = (b/η) *
        (gridValue E L dt T g u φ f / gridValue E L dt T g u φ F -
          gridValue E L dt T g u 0 f / gridValue E L dt T g u 0 F) := by
  have hpos := lt_of_lt_of_le hη he
  obtain ⟨O,hO,hs⟩ := h.rates z hg hc.lower ht hL hpos hprice
  let P ψ := Reduction.profile L dt g u ψ (start E n dt T) R (stage E n dt T s)
  have hP (ψ) : ExactState dt (stage E n dt T s) V (normalized (P ψ) F) :=
    ExactState.scale (A:=P ψ) (h.profile z hL ψ) _
  have hQ (ψ) : SlotRule (normalized (P ψ) F) O dt g ψ := (hs ψ).scale _
  have hnil (ψ f) : P ψ f [] = gridValue E L dt T g u ψ f := profile_nil _ _ _ _ _ _ _ _ _
  have hu := spin_contrast (hP φ) (hP 0) (hQ φ) (hQ 0) z.step hpos hη he hp
  obtain ⟨c,hw⟩ := hO.cost
  have hext := h.feed.1.control z hw.discount hc
    (fun y => (hP φ).contrast (hP 0) (b/η) y F)
    (contrast_unit ((hnil φ F).trans_ne ha) ((hnil 0 F).trans_ne hb) _)
    (fun Λ hΛ => hu.dual hO hw hf h₀ Λ hΛ)
  have hh := hu.bound hO (e:=1) (at_blank hf h₀ (fun y W _ => hext y W))
  refine ⟨_,c,O,hO,hw,hu,?_,hh,hu.charged hO hw hh,fun f => by rw [contrast_nil,hnil,hnil,hnil,hnil]⟩
  simp [contrast,normalized,hnil,ha]

theorem March.response (h : March E dt T q δ g u s V R) (z : Detailed E n dt T)
    (hg : 0 < g) (hx : 2^30*g ≤ spinScale q s) (hc : EndScale q δ s T)
    (ht : 2^29*g/q ≤ T) (hu : 2^23*g*spinScale q s ≤ T) (hL : Surface L)
    (hη : 0 < η) (he : η ≤ g^3) (hp : ∀ x, |φ x| ≤ dt*η)
    (hf : Gas.Good σ ∅ F) (h₀ : F (blank _ Mark) = 1) (hS : Gas.Good σ S f)
    (ha : gridValue E L dt T g u φ F ≠ 0) (hb : gridValue E L dt T g u 0 F ≠ 0) :
    |gridValue E L dt T g u φ f / gridValue E L dt T g u φ F -
      gridValue E L dt T g u 0 f / gridValue E L dt T g u 0 F| ≤ vol S * η / g^3 := by
  obtain ⟨A,_,_,_,_,_,_,hu,_,hf'⟩ := h.comparison z hg hc ht hL
    (price_small hg (spinScale_pos (q:=q) h.feed.1.1.scale) z.temp hx hu) hη he
    (fun _ => sum_le_sum fun x _ => hp x) hf h₀ ha hb
  have hh := hu false (W:=[]) hS (by simp)
  simp only [hf',abs_mul,abs_of_pos (show 0 < g^3/η by positivity),List.length_nil,
    pow_zero,mul_one,one_mul] at hh
  rw [le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ hη] at hh
  rwa [mul_comm _ (g^3)]

end Reduction

end Kondo
