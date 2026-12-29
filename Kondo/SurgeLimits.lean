module

public import Kondo.FixedCanonicalHigh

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

theorem limit_compare {x y k : ℕ → ℝ} {K : ℝ} (hp : 0 < K) (hk : Tendsto k atTop (𝓝 K))
    (hb : ∀ᶠ m in atTop, 0 ≤ x m ∧ x m ≤ k m*y m ∧ y m ≤ 1/4) :
    liminf x atTop ≤ K*liminf y atTop ∧ limsup x atTop ≤ K*limsup y atTop := by
  have hx := isBoundedUnder_of_eventually_ge (hb.mono fun _ h => h.1)
  have hy := isBoundedUnder_of_eventually_le (hb.mono fun _ h => h.2.2)
  have he (p q : ℝ) (h : K*q < p) :
      ∀ᶠ m in atTop, y m < q → x m < p := by
    filter_upwards [hb,hk.eventually (lt_mem_nhds hp),
      (hk.mul_const q).eventually (gt_mem_nhds h)] with m hb' ht ht' hm
    exact lt_of_le_of_lt hb'.2.1 ((mul_lt_mul_of_pos_left hm ht).trans ht')
  constructor
  · by_contra! h
    obtain ⟨p,hp',hxp⟩ := exists_between h
    obtain ⟨q,hq,hpq⟩ := exists_between ((lt_div_iff₀' hp).mpr hp')
    have hf := frequently_lt_of_liminf_lt hy.isCoboundedUnder_ge hq
    obtain ⟨m,h₁,h₂,h₃⟩ := (hf.and_eventually ((eventually_lt_of_lt_liminf hxp hx).and
      (he p q ((lt_div_iff₀' hp).mp hpq)))).exists
    exact (h₃ h₁).not_ge h₂.le
  by_contra! h
  obtain ⟨p,hp',hxp⟩ := exists_between h
  obtain ⟨q,hq,hpq⟩ := exists_between ((lt_div_iff₀' hp).mpr hp')
  have hf := frequently_lt_of_lt_limsup hx.isCoboundedUnder_le hxp
  obtain ⟨m,h₁,h₂,h₃⟩ := (hf.and_eventually ((eventually_lt_of_limsup_lt hq hy).and
    (he p q ((lt_div_iff₀' hp).mp hpq)))).exists
  exact (h₃ h₂).not_ge h₁.le

theorem compare_limits (hg : 0 ≤ g) (hu : 0 < u) (hc : 3*g/4+u/2 ≤ 1) (ht : 0 < T)
    {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 T)) (c d : ℕ → Bool) :
    let b := fun (e : ℕ → Bool) m => Fluct.second g u (θ m) (e m) m
    liminf (b c) atTop ≤ factor u T * liminf (b d) atTop ∧
      limsup (b c) atTop ≤ factor u T * limsup (b d) atTop := by
  intro b
  refine limit_compare (lt_of_lt_of_le zero_lt_one (majorant hu ht).1)
    ((continuous_factor hu ht).tendsto.comp hθ) ?_
  filter_upwards [hθ.eventually (lt_mem_nhds ht)] with m hm
  have h := Kubo.size hg hu.le hm (c m) m
  refine ⟨h.1.trans h.2.1,?_,(Kubo.size hg hu.le hm (d m) m).2.2.1⟩
  simp only [b,Fluct.second,Function.comp_apply,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (magnetic hg hu hc hm m (c m) (d m)) (sq_nonneg _)

end Surge

end Kondo
