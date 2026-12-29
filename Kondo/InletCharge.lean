module

public import Kondo.InletReset

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Curie

open Kondo.Gas

variable {X V : Type} [Fintype X] [Fintype V] {π : X → V}
  {q s g dt T h b η a β : ℝ} {Z : VertexPoly X} {O : X → Dir → VertexPoly X}
  {i j : V} {x : X} {c : Rates X V} {σ : Spins π} {S R B : Finset V}
  {f F : Obs X} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop} {t : V → ℝ}

theorem Control.part_charged (H : Control A σ O ξ c dt β g b q s)
    (hf : Gas.Good σ {i} f) (hp : Charged π {i} (spinTag none) f)
    (hx : π x = i) :
    |A false (used x f) [] - ξ false x * A true (addAt x none f) []| ≤
      dt*3*g*activeFee q s := by
  have hs := H.cost.stable
  have he : π x ∈ ({i} : Finset V) := mem_singleton.mpr hx
  have hh (z : Dir) :
      flash c σ ∅ (spinTag none) {i} (addAt x (some z) f) (axis z) (spinScale q s) := by
    have hd : Gas.Good σ ({i} ∪ ∅) f := by simpa using hf
    have hl := hp.add hd x (notMem_empty _) (some z)
    rw [insert_eq_of_mem he] at hl
    exact ⟨hf.add_mem he _,Or.inr ⟨{i},by simp,by simp,hl,by simp [price,toll,H.cost.scale]⟩⟩
  refine H.part (spinScale_pos (q:=q) H.rates.scale).le (fun j => (hs.toll_pos _ j).le)
    (hs.flash_travels σ ∅ (spinTag none)) hh (fun hp => ?_) (H.active_fee x)
  simpa only [List.length_nil,pow_zero,one_mul] using H.charged.flash H.bound hs.pos
    zero_le_one (spinTag_ne none) false (W:=[]) (by simp) hp

end Curie

end Reduction

end Kondo
