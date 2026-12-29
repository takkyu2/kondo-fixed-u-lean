module

public import Kondo.TieMatrix

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub

namespace Tied

variable {I X : Type} {C D : I → I → ℝ} {x y u v : I} {R : List I}
  {A B : Gas.Field X → Gas.Field X → ℝ} {Z : List X} {i : X} {b c : Bool}
  {W Y : List (Gas.Field X)} {f : Obs X} {φ : X → ℝ} {dt g h r a : ℝ}

variable {V : Type} [Fintype V] {π : X → V} {τ : X → ℝ}
  {o : V → ℕ} {J : V → V → ℝ} {T : ℝ} {E : Levels (oneBody J)}
  {F : X → X → ℝ} {U : V → Mono}

theorem form_trace (o : V → ℕ) (J : V → V → ℝ) (T : ℝ) (E : Levels (oneBody J))
    (U : V → Mono) (Y : Op V) (hz : (i::Z).Pairwise (earlier π τ)) (hw : Ordered π τ (i::Z) W)
    (ih : ∀ A, Ordered π τ Z A → records π Z dt g r φ (freeGrid π τ E T) U A =
        gibbs (kinetic o J) T false (Y * (evalWord o J π τ A * Gas.packet U))) :
    localForm (dt*r) i (records π Z dt g r φ (freeGrid π τ E T) U) W =
      gibbs (kinetic o J) T false
        (Y * (tiedPoly o J π τ (dt*r) i * (evalWord o J π τ W * Gas.packet U))) := by
  have hp (s : Bool) : Ordered π τ Z (countPair i s ++ W) := hw.pair hz s s
  rw [localForm,ih W hw.tail,ih _ (hp true),ih _ (hp false),ih _ (ordered_four hw hz)]
  simp only [tiedPoly,eval_append,add_mul,sub_mul,one_mul,smul_mul_assoc,mul_add,mul_sub,
    mul_smul_comm,map_add,map_sub,map_smul,smul_eq_mul,mul_assoc]

theorem records_trace (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (E : Levels (oneBody J)) (U : V → Mono)
    (hz : Z.Pairwise (earlier π τ)) (hn : Z.Nodup) (hw : Ordered π τ Z W) :
    records π Z dt g r φ (freeGrid π τ E T) U W =
    gibbs (kinetic o J) T false
      (backwards (tiedFactor o J π τ (exchangeAmp X g dt) φ (dt*r)) Z *
        (evalWord o J π τ W * Gas.packet U)) := by
  induction Z generalizing W U with
  | nil =>
    rw [show backwards (tiedFactor o J π τ (exchangeAmp X g dt) φ (dt*r)) [] = 1 by
        simp [backwards],one_mul,separate hj ht U (show neutral (evalWord o J π τ W) from
          neutral_prod o J (W.map (Gas.stamp π τ)))]
    change packetTrace U * pf (Gas.kernel (freeGrid π τ E T)) W = _
    have he := grid_pf ho hj ht E 0 hw.even hw.order
    rw [pf_map _ _ _ (mixed_whole _ _)] at he
    rw [he]
  | cons i Z ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hn
    have hq := (List.pairwise_cons.mp hz).2
    have hb (P : V → Mono) := form_trace o J T E P _ hz hw (fun A hA => ih P hq hd hA)
    rw [records_cons hi (before_off hw),backwards_cons,row_tied]
    rw [hb U,hb (Gas.attach π i none U)]
    refine congrArg (_ + ·) (congrArg (_ + ·) (sum_congr rfl fun a _ => ?_))
    refine congrArg (_ * ·) (sum_congr rfl fun b _ => ?_)
    exact congrArg (_ * ·) (ih _ hq hd (hw.pair hz (Gas.flip (axis a) b) b))

end Tied

end Reduction

end Kondo
