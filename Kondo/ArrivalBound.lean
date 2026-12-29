module

public import Kondo.ArrivalShrink

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X V : Type} {π : X → V} {q s r g u dt T h b d e a M β : ℝ}
  {Z : VertexPoly X} {O : X → Dir → VertexPoly X} {z : Dir} {l : List (Token X)}
  {i j : V} {t : V → ℝ} {x : X} {c : Rates X V}

variable [Fintype X] {σ : Spins π} {S R B : Finset V} {f F : Obs X} {α p : Gas.Tag}
  {W : List (Gas.Field X)} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop}

theorem Majorant.start (h : Majorant A σ r e 1) (hc : Stable c π r) :
    ∃ n : ℕ, ChargedBound A σ c r e (n+1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/c.δ)
  refine ⟨n,?_⟩
  intro y R B f W α _ hf hα hq hw
  have hr := hc.pos
  have hv := vol_pos (R ∪ B)
  by_cases he : R = ∅
  · subst R
    rw [hq.empty hα]
    simp [price]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have hp := (hc.toll_le B i).trans (hc.price_mem B hi)
  have h1 : 1 ≤ ((n:ℝ)+1)*price c B R :=
    ((div_lt_iff₀ hc.δp).mp hn).le.trans
      (mul_le_mul (by linarith) hp hc.δp.le (by positivity))
  refine (h y hf hw).trans ?_
  have ht := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ r^W.length * vol (R ∪ B))
  linarith only [ht]

variable [Fintype V]

theorem SpinResponse.charged (H : SpinResponse π A O dt g b ξ)
    (k : SpinRates π O dt β g b q s) (hc : SpinCost π O dt g q s c)
    (hu : Majorant A σ (highPrice s) e 1) : ChargedBound A σ c (highPrice s) e 1 := by
  obtain ⟨n,hn⟩ := hu.start hc.stable
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    have hr := hc.stable.pos
    have hs := H.shrink k hc (hu.raise hr (by simp; positivity)) (by positivity) hn
    intro y R B f W α hd hf hα hq hw
    have hv := vol_pos (R ∪ B)
    have hp := hc.stable.price_nonneg B R
    refine (hs y hd hf hα hq hw).trans ?_
    gcongr
    push_cast
    linarith

end Reduction

end Kondo
