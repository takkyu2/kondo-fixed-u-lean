module

public import Kondo.ChainLink
public import Kondo.RateScale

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

structure Gate (dt : ℝ) (C U d : I → I → ℝ) (s : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1
  travel : Travel d
  noise : Noise.Gaussian C (36*amp s)
  flip : ∀ i j, C j i = -C i j
  symmetric : ∀ i j, U j i = U i j
  row : Rows U d  (3/2)
  high : Rows (weighted dt C) d (2^26/s)

theorem Gate.tight (hg : Gate dt C U d s) :
    allowance s/highPrice s * (2^26/s) ≤ 1/2 := by
  have hs := hg.pos
  have ha := amp_pos hs
  unfold allowance highPrice
  field_simp
  norm_num

omit [Fintype M] in
theorem Gate.permit (hg : Gate dt C U d s) (hq : 0 < q)
    (hv : Localized V d q (highPrice s) (allowance s)) :
    Permit C U (joined dt C V) d (36*amp s) (220*amp s) (lowPrice s) q := by
  have hs := hg.pos
  have ha := amp_pos hs
  rw [show highPrice s = 36*amp s+220*amp s by unfold highPrice; ring] at hv
  refine permit_of_rows hg.flip hg.noise (by positivity) (by positivity)
    (by unfold lowPrice; positivity) hq hg.travel hg.row ?_ hg.high hv
    (by unfold allowance; positivity) ?_
  · unfold lowPrice; linarith only [ha]
  unfold allowance; field_simp; norm_num

theorem Gate.reduce (hg : Gate dt C U d s) (hq : 0 < q)
    (hv : Localized V d q (highPrice s) (allowance s))
    (ho : ∀ i, InSector 1 (V i))
    (hn : Localized (rest V) d q (highPrice s) a) :
    ∃ P, (∀ i, InSector 1 (P i)) ∧ Localized P d q (lowPrice s) a ∧
      ∀ i, Exact C U (joined dt C V) (rest V i) (P i) := by
  obtain ⟨P,hp,he,hb⟩ := (hg.permit hq hv).map hg.travel ho (rest_odd ho)
  rw [show 36*amp s +220*amp s = highPrice s by unfold highPrice; ring] at hb
  exact ⟨P,hp,fun i => (hb i).trans (hn i),he⟩

end Reduction

end Kondo
