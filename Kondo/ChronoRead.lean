module

public import Kondo.ChronoValue

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied

variable {V X : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B D S Y : Op V} {T g u dt : ℝ} {η : V → ℝ}
  {π : X → V} {τ : X → ℝ} {F : X → X → ℝ} {i : X}
  {W U : List (Gas.Field X)} {Z : List X} {f : Obs X}

open Event

variable {l : List (Event X V)} {ω : Op V →ₗ[ℝ] ℝ}
  {C : Gas.Field X → Gas.Field X → ℝ}

theorem Emits.left (h : Emits o J π τ T dt g u F l) (hd : Only D) :
    Emits o J π τ T dt g u F (spin D::l) := by
  intro W S hs hw he ν
  have hx := h (hd.mul hs) (W:=W) hw he
  have hw' : neutral (evalWord o J π τ W) := neutral_prod _ _ _
  rw [rowRead,observe_head (spin D) (D:=D) (fun _ => rfl),backwards_cons,action,mul_assoc,
    ← mul_assoc D,(hd.slide _ hw').eq,mul_assoc (evalWord _ _ _ _ W)]
  exact hx

theorem Emits.leg (h : Emits o J π τ T dt g u F l) {e : Gas.Field X}
    (hz : (e.2.1::places l).Pairwise (earlier π τ)) :
    Emits o J π τ T dt g u F (Event.leg e::l) := by
  intro W S hs hw he ν
  change Guide π τ (e.2.1::places l) W at hw
  have hi : inputs (Event.leg e::l) = inputs l ++ [e] := by simp [inputs]
  rw [hi,List.append_assoc] at he
  have hx := h hs (hw.push (U:=[e]) hz (by simp) (by simp)) he
  rw [rowRead,observe_head (Event.leg e) (D:=1) (fun _ => rfl),one_mul,hi,List.append_assoc,
    backwards_cons,action,mul_assoc]
  refine hx.trans ?_
  simp only [ν,evalWord,Wick.product,List.singleton_append,List.map_cons,List.prod_cons,mul_assoc]

theorem emits_nil (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (E : Levels (oneBody J)) :
    Emits o J π τ T dt g u (freeGrid π τ E T) [] := by
  intro W S hs hw he ν
  have hf := grid_pf ho hj ht E 0 (W:=W) he hw.order
  rw [pf_map _ _ _ (mixed_whole _ _)] at hf
  rw [show backwards (action o J π τ dt g u) [] = 1 from rfl,one_mul]
  unfold ν
  rw [hs.separate o hj ht (show neutral (evalWord o J π τ W) from neutral_prod _ _ _),← hf]
  change gibbs (kinetic o J) T false (1*S) * pf (Gas.kernel _) W = _
  rw [one_mul]

end Chrono

end Reduction

end Kondo
