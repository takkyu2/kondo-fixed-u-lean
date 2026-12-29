module

public import Kondo.SurgeLocal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

variable (L : Levels (H o J g u))

theorem fast_local (h : Grid o J g u) (hx : Lieb.Local o p X) : Fast L o p X 32 :=
  ⟨by norm_num,fun t => propagate L h t hx⟩

theorem raw (h : Grid o J g u) (T : ℝ) (i : V × Bool) :
    LegBound o L T (leg o i)ᵀ := by
  have he := (margin_bounds T).1
  have hx := trans_leg h.inj i
  refine ⟨hx.2.1.mono (by linarith),fun t => ?_⟩
  have hh := propagate L h t hx
  have h1 := mul_le_mul_of_nonneg_right he (Real.exp_pos (1024* |t|)).le
  exact ⟨hh.1.mono h1,hh.2.mono h1⟩

theorem lowered (h : Grid o J g u) (T : ℝ) (i : V × Bool) (r a : ℝ)
    (ha : 0 ≤ a) (hb : a*Lieb.cost ≤ margin T) :
    LegBound o L T (a • blur L r (leg o i)) := by
  have hi := local_leg h.inj i
  refine ⟨((blur_cap L hi.2.1 _).scale a).mono (by rwa [abs_of_nonneg ha]),fun t => ?_⟩
  have hm := smoothed_pair L h hi t r
  have hn : |a| * (Lieb.cost * Real.exp (1024* |t|)) ≤ margin T * Real.exp (1024* |t|) := by
    rw [abs_of_nonneg ha,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  unfold Both
  rw [map_smul,map_smul]
  exact ⟨(hm.1.scale a).mono hn,(hm.2.scale a).mono hn⟩

theorem fast_point (h : Grid o J g u) (T : ℝ) (i : V × Bool) (t : ℝ) :
    Both L t 1 (point L T (leg o i)) o (16 * margin T^2 * Real.exp (1024* |t|)) := by
  have hx := raw L h T i
  have hy : LegBound o L T (blur L 0 (leg o i)) := by
    simpa only [one_smul] using lowered L h T i 0 1 zero_le_one
      (by simpa only [one_mul] using (margin_bounds T).2.1)
  have hz : LegBound o L T (second L T (leg o i)) :=
    lowered L h T i _ _ (Real.exp_pos _).le (margin_bounds T).2.2
  have ha := hx.pair hy t
  have hb := hz.pair hx t
  unfold Both
  rw [point,map_sub,map_sub]
  exact ⟨(ha.1.sub hb.1).mono (by linarith),(ha.2.sub hb.2).mono (by linarith)⟩

theorem fast_witness (h : Grid o J g u) (T : ℝ) :
    Fast L o 1 (witness L o T) (32 * margin T^2 * Fintype.card V) := by
  refine ⟨by positivity,fun t => ?_⟩
  have ha := fun i (_ : i ∈ (univ : Finset (V × Bool))) => fast_point L h T i t
  have hn : ∑ _ : V × Bool, 16 * margin T^2 * Real.exp (1024* |t|) ≤
      32 * margin T^2 * Fintype.card V * Real.exp (1024* |t|) := by
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  unfold Both
  rw [witness,map_sum,map_sum]
  exact ⟨(Ripple.sum _ fun i hi => (ha i hi).1).mono hn,
    (Ripple.sum _ fun i hi => (ha i hi).2).mono hn⟩

theorem clash (h : Grid o J g u) (T : ℝ) :
    let S := witness L o T
    Cap (comm S Sᵀ) (128 * margin T^3 * Fintype.card V) := by
  have hx : Fast L o 1 (witness L o T)ᵀ (32 * margin T^2 * Fintype.card V) :=
    ⟨by positivity,witness_cost L h T⟩
  have hh := local_comm L h.inj abs_one hx (by rw [transpose_transpose]; exact fast_witness L h T) T
  dsimp only
  rw [comm_swap]
  simpa only [neg_one_smul] using (hh.scale (-1)).mono
    (b := 128 * margin T^3 * Fintype.card V) (by rw [abs_neg,abs_one]; exact le_of_eq (by ring))

end Surge

end Kondo
