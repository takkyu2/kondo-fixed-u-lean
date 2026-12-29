module

public import Kondo.PinchBalance
public import Kondo.LiebMany

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pinch

open Lieb

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P : Op V} {g u T a b t : ℝ} {ω : Probe V}

def margin (T : ℝ) := 32 + toll T * Lieb.cost

theorem margin_bounds (T : ℝ) :
    32 ≤ margin T ∧ Lieb.cost ≤ margin T ∧ toll T * Lieb.cost ≤ margin T := by
  unfold margin
  have h := mul_le_mul_of_nonneg_right (toll_pos T) Lieb.cost_pos.le
  have hc := Lieb.cost_pos
  exact ⟨by linarith,by linarith,by linarith⟩

theorem margin_pos (T : ℝ) : 0 < margin T :=
  (by norm_num : (0:ℝ) < 32).trans_le (margin_bounds T).1

theorem trans_leg (ho : Function.Injective o) (i : V × Bool) :
    Lieb.Local o (-1) (leg o i)ᵀ := by
  refine ⟨by norm_num,(Lieb.transpose (unit_leg ho i)).mono (by norm_num),{i.1},by simp,?_,?_⟩
  · unfold leg c
    change Confined o {i.1} (place o i.1 true (lower i.2))ᵀ
    rw [place_trans]
    exact Confined.put (lower_odd _).transpose (mem_singleton_self _)
  intro j hj s
  have h : (j,s) ≠ i := by intro he; exact hj (by rw [← he]; simp)
  rw [bracket,neg_one_smul,sub_neg_eq_add,add_comm,Lieb.delta ho,ite_eq_right h]

theorem blur_trans (L : Levels A) (r : ℝ) (X : Op V) :
    (blur L r X)ᵀ = blur L (-r) Xᵀ := by
  apply Slab.rep_inj L
  ext i j
  simp only [blur,L.rep_trans,Matrix.transpose_apply,paint_entry,smooth]
  congr 2
  ring

variable (L : Levels (H o J g u))

def LegBound (o : V → ℕ) (L : Levels A) (T : ℝ) (X : Op V) :=
  Cap X (margin T) ∧ ∀ t, Both L t (-1) X o (margin T * Real.exp (1024* |t|))

theorem single (h : Grid o J g u) (T : ℝ) (i : V × Bool) :
    LegBound o L T (leg o i) := by
  have he := (margin_bounds T).1
  refine ⟨(unit_leg h.inj i).mono (by linarith),fun t => ?_⟩
  have hh := propagate L h t (local_leg h.inj i)
  have h1 := mul_le_mul_of_nonneg_right he (Real.exp_pos (1024* |t|)).le
  exact ⟨hh.1.mono h1,hh.2.mono h1⟩

theorem raised (h : Grid o J g u) (T : ℝ) (i : V × Bool) (r a : ℝ)
    (ha : 0 ≤ a) (hb : a*Lieb.cost ≤ margin T) :
    LegBound o L T (a • (blur L r (leg o i))ᵀ) := by
  rw [blur_trans]
  have hi := trans_leg h.inj i
  refine ⟨((blur_cap L hi.2.1 _).scale a).mono (by rwa [abs_of_nonneg ha]),fun t => ?_⟩
  have hm := smoothed_pair L h hi t (-r)
  have hn : |a| * (Lieb.cost * Real.exp (1024* |t|)) ≤ margin T * Real.exp (1024* |t|) := by
    rw [abs_of_nonneg ha,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  unfold Both
  rw [map_smul,map_smul]
  exact ⟨(hm.1.scale a).mono hn,(hm.2.scale a).mono hn⟩

end Pinch

end Kondo
