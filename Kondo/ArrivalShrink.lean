module

public import Kondo.ArrivalFlash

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

variable [Fintype V]

theorem SpinResponse.shrink (H : SpinResponse π A O dt g b ξ)
    (k : SpinRates π O dt β g b q s) (hc : SpinCost π O dt g q s c)
    (hu : Majorant A σ (highPrice s) e M) (hm : 0 ≤ M)
    (h : ChargedBound A σ c (highPrice s) e M) :
    ChargedBound A σ c (highPrice s) e (M/2) := by
  intro y R B f W α hd hf hα hq hw
  have hr := hc.stable.pos
  have hv := vol_pos (R ∪ B)
  by_cases he : R = ∅
  · subst R
    rw [hq.empty hα]
    simp [price]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have ht : ∀ j, 0 ≤ toll c B j := fun j => (hc.stable.toll_pos _ _).le
  have tr := hc.stable.flash_travels σ B α
  have hh (x : X) (hx : π x = i) (g : Obs X) (hg : Gas.Good σ (R ∪ B) g)
      (hh : Charged π R α g) (z : Dir) :
      flash c σ B α (R ∪ B) (addAt x (some z) g) (axis z) (price c B R) := by
    have hx' : π x ∈ R := hx.symm ▸ hi
    have ha := hh.add hg x (disjoint_left.mp hd hx') (some z)
    rw [insert_eq_of_mem hx'] at ha
    exact ⟨hg.add_mem (mem_union_left _ hx') _,Or.inr ⟨R,hd,rfl,ha,le_rfl⟩⟩
  have hs := H.remove k hu hm hw (hc.stable.price_nonneg B R) ht tr hf
    (mem_union_left B hi) (Charged π R α) (hq.difference σ i) (fun x _ hg => hg.vacant x) hh
    (fun hg => h.flash hu hr hm hα y hw hg) (h.reset hc.stable hm y hw hd hf hα hq hi)
    (hc.charged k B hi)
  exact hs.trans_eq (by ring)

end Reduction

end Kondo
