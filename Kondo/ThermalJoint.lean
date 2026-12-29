module

public import Kondo.ThermalPlane
public import Kondo.FieldCusp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

variable {g u T S : ℝ}

theorem bulk_continuous (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => freeBulk g u p.1 p.2) (T,h) := by
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have he : Continuous (fun p : ℝ × ℝ => |p.1 - T| * Real.log 8 + |p.2 - h|/2) := by fun_prop
  have hv := he.tendsto (T,h)
  simp only [sub_self,abs_zero,zero_mul,zero_div,zero_add] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hv (Eventually.of_forall (fun p => dist_nonneg)) ?_
  filter_upwards [(continuous_fst.tendsto (T,h)).eventually (lt_mem_nhds ht)] with p hp
  rw [Real.dist_eq]
  exact bulk_change hg hu hp ht _ _

theorem temperature_continuous (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) :
    ContinuousAt (fun t => freeBulk g u t h) T :=
  (bulk_continuous hg hu ht h).comp (f:=fun t : ℝ => (t,h))
    (continuousAt_id.prodMk continuousAt_const)

theorem below_secant (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) {h : ℝ} (hh : 0 < h) :
    cubeMagnetization g u T ≤ (freeBulk g u T 0 - freeBulk g u T h)/h := by
  apply le_of_tendsto (derivative hg hu ht)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)] with x hx he
  simp only [bulk_eq hg hu ht]
  exact rising ht g u hx hh (le_of_lt he)

theorem magnetic_upper (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    UpperSemicontinuousAt (cubeMagnetization g u) T := by
  intro a ha
  obtain ⟨h,hh,he⟩ := ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)).and
    ((derivative hg hu ht).eventually (gt_mem_nhds ha))).exists
  have hf := ((temperature_continuous hg hu ht 0).sub
    (temperature_continuous hg hu ht h)).div_const h
  filter_upwards [hf.eventually (gt_mem_nhds he),lt_mem_nhds ht] with t hv hx
  exact (below_secant hg hu hx hh).trans_lt hv

theorem magnetic_continuous (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (hz : cubeMagnetization g u T = 0) : ContinuousAt (cubeMagnetization g u) T := by
  refine tendsto_order.mpr ⟨?_,fun _ h => magnetic_upper hg hu ht _ h⟩
  intro b hb
  rw [hz] at hb
  filter_upwards [lt_mem_nhds ht] with t hx
  exact hb.trans_le (interval hg hu hx).1

end Tiling

end Kondo
