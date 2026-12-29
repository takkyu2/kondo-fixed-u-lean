module

public import Kondo.KuboPrice
public import Kondo.FluctPrice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open Reduction.SectorField OrderingField Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {T g u h : ℝ} {c : Bool} {m : ℕ}

theorem same {a b : ℕ → ℝ} (hw : ∀ᶠ m in atTop, 0 ≤ a m ∧ a m ≤ b m ∧ b m ≤ 1/4)
    (h : Tendsto (fun m => b m-a m) atTop (𝓝 0)) :
    liminf a atTop = liminf b atTop ∧ limsup a atTop = limsup b atTop := by
  have hal := isBoundedUnder_of_eventually_ge (hw.mono fun _ k => k.1)
  have hah := isBoundedUnder_of_eventually_le (hw.mono fun _ k => k.2.1.trans k.2.2)
  have hbl := isBoundedUnder_of_eventually_ge (hw.mono fun _ k => k.1.trans k.2.1)
  have hbh := isBoundedUnder_of_eventually_le (hw.mono fun _ k => k.2.2)
  have hle := hw.mono fun _ k => k.2.1
  have hv (ε : ℝ) (he : 0 < ε) :
      liminf b atTop - ε ≤ liminf a atTop ∧ limsup b atTop - ε ≤ limsup a atTop := by
    have hs : ∀ᶠ m in atTop, b m-ε ≤ a m :=
      (h.eventually (gt_mem_nhds he)).mono fun m k => sub_le_comm.mp (le_of_lt k)
    have hb := isBoundedUnder_of_eventually_ge (show ∀ᶠ m in atTop, -ε ≤ b m-ε from
      hw.mono (fun m k => by linarith only [k.1,k.2.1]))
    rw [← liminf_sub_const atTop b ε hbh.isCoboundedUnder_ge hbl,
      ← limsup_sub_const atTop b ε hbh hbl.isCoboundedUnder_le]
    exact ⟨liminf_le_liminf hs hb hah.isCoboundedUnder_ge,
      limsup_le_limsup hs hb.isCoboundedUnder_le hah⟩
  refine ⟨le_antisymm (liminf_le_liminf hle hal hbh.isCoboundedUnder_ge) ?_,
    le_antisymm (limsup_le_limsup hle hal.isCoboundedUnder_le hbh) ?_⟩
  · by_contra! hx
    linarith only [hx,(hv _ (half_pos (sub_pos.mpr hx))).1]
  by_contra! hx
  linarith only [hx,(hv _ (half_pos (sub_pos.mpr hx))).2]

end Kubo

end Kondo
