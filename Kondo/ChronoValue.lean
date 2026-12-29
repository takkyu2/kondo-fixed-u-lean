module

public import Kondo.ChronoCost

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

theorem Emits.node (h : Emits o J π τ T dt g u F l)
    (hz : (i::places l).Pairwise (earlier π τ)) : Emits o J π τ T dt g u F (bulk i::l) := by
  intro W S hs hw he ν
  change Guide π τ (i::places l) W at hw
  change (-1:ℝ)^(inputs l ++ W).length = 1 at he
  have hi (x) (hx : x ∈ places l) : x ≠ i :=
    fun e => irreversible _ _ _ ((List.pairwise_cons.mp hz).1 i (e ▸ hx))
  have hh : i ∉ slotsOf l := fun h => hi i ((membership l).1 _ h) rfl
  have ho : Off i (inputs l ++ W) := by
    intro e h
    rcases List.mem_append.mp h with hm|hm
    · exact hi _ ((membership l).2 _ hm)
    intro he
    exact irreversible π τ _ (he ▸ hw.before e hm i List.mem_cons_self)
  unfold ν
  rw [read_bulk hh ho,backwards_cons,mul_assoc,action,tiedFactor,Pi.zero_apply,zero_smul,
    zero_add,add_mul,mul_add,map_add,h.form hz hs hw he]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
    smul_eq_mul]
  refine congrArg (_ + ·) (sum_congr rfl fun a _ => ?_)
  refine sum_congr rfl fun b _ => ?_
  refine congrArg (exchangeAmp X g dt i a * ·) (congrArg (sg (axis a) b * ·) ?_)
  have hp := h ((Only.basis (π i) (some a)).mul hs)
    (hw.pair hz (Gas.flip (axis a) b) b) (insert_even he (legPair i a b) (by norm_num [legPair]))
  have hw' : neutral (evalWord o J π τ W) := neutral_prod _ _ _
  refine hp.trans ?_
  rw [show ((true,i,Gas.flip (axis a) b)::(false,i,b)::W) = legPair i a b ++ W from rfl]
  simp only [spinTag,vertexMat,eval_append,mul_assoc]
  rw [← mul_assoc (atSite _ _), (hw' (π i) (axis a)).eq,mul_assoc (evalWord o J π τ W)]

end Chrono

end Reduction

end Kondo
