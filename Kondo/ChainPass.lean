module

public import Kondo.ChainGate
public import Kondo.ChainShrink

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

open Kondo.Mesh

variable {I M L D : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b c h p q r s t u v : ℝ} {m : List M} {i j : I}
  {C U H : I → I → ℝ} {J V P Q R N : I → Poly I M} {G : Input I M}
  {dt : ℝ} {X Y : Poly I M} {k : Key I M}
variable {W Z : I → Wire I M} {w : Wire I M}
variable [Fintype I] [Fintype M]
variable {d' : I → I → ℝ}

structure Transmit (dt : ℝ) (C U : I → I → ℝ) (V P Q : I → Poly I M) : Prop where
  response : Loaded (cables V) dt C U P Q
  odd : ∀ i, InSector 1 (Q i)
  exactness : ∀ i, Exact C U (joined dt C V) (V i) (Q i)

theorem Gate.transmit (hg : Gate dt C U d s) (hq : 0 < q)
    (hv : Localized V d q (highPrice s) (allowance s))
    (ho : ∀ i, InSector 1 (P i))
    (he : ∀ i, Exact C U (joined dt C V) (rest V i) (P i)) :
    ∃ Q, Transmit dt C U V P Q := by
  have hs := hg.pos
  have ha := amp_pos hs
  have hw := hv.cables hg.travel hq (by unfold highPrice; positivity)
  have hr : (0:ℝ) ≤ 2^26/s := by positivity
  obtain ⟨Q,h⟩ := load hw hg.travel hq hr hg.high hg.tight U P
  obtain ⟨ho',he'⟩ := h.apply ho he hw hg.travel hq hr hg.high hg.tight
  exact ⟨Q,h,ho',he'⟩

theorem Transmit.shrink (hz : Transmit dt C U V P Q) (hg : Gate dt C U d s)
    (hd : ∀ i j, d' i j ≤ d i j)
    (hq : 0 < q) (hh : 0 ≤ h)
    (hv : Localized V d (q*s) (highPrice s) (allowance s))
    (hp : Localized P d (q*s) (lowPrice s) (h*cubicScale s)) :
    Localized (rest (push U Q)) d' (q*descend s) (highPrice (descend s))
      (h*cubicScale (descend s)) := by
  have hs := hg.pos
  have ha := amp_pos hs
  have hq' := mul_pos hq hs
  have hb : 0 < lowPrice s := by unfold lowPrice; positivity
  have hw := hv.cables hg.travel hq' (by unfold highPrice; positivity)
  have hn := hz.response.remainder_bound hw hg.travel hq' hb (by positivity)
    hg.high hg.tight hp
  have hu : Rows (fun i j => U j i) d 2 := by
    intro i
    simp_rw [hg.symmetric i]
    exact (hg.row i).trans (by norm_num)
  have h₁ := hn.advance hg.travel hq' hb (by unfold cubicScale; positivity) hu
  rw [show 2*(2*(h*cubicScale s)) = 4*(h*cubicScale s) by ring] at h₁
  exact shrink_rest hd hs hq hh (fun i => .sum _ _ (fun j _ => (hz.odd j).smul _)) h₁

theorem Gate.transition (hg : Gate dt C U d s) (hd : ∀ i j, d' i j ≤ d i j)
    (hq : 0 < q) (hh : 0 ≤ h)
    (hv : Localized V d (q*s) (highPrice s) (allowance s))
    (ho : ∀ i, InSector 1 (V i))
    (hn : Localized (rest V) d (q*s) (highPrice s) (h*cubicScale s)) :
    ∃ P Q, Localized P d (q*s) (lowPrice s) (h*cubicScale s) ∧
      Transmit dt C U V P Q ∧
      Localized (rest (push U Q)) d' (q*descend s) (highPrice (descend s))
        (h*cubicScale (descend s)) := by
  have hqs := mul_pos hq hg.pos
  obtain ⟨P,hP,hp,he⟩ := hg.reduce hqs hv ho hn
  obtain ⟨Q,hQ⟩ := hg.transmit hqs hv hP he
  exact ⟨P,Q,hp,hQ,hQ.shrink hg hd hq hh hv hp⟩

end Reduction

end Kondo
