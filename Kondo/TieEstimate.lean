module

public import Kondo.TieScalar

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub Kondo.DOS

namespace Tied

variable {m n : ℕ} {g u T h : ℝ} {η : Cube m → ℝ} {o : Cube m → ℕ}
  {E : Levels (oneBody (cubeJ m))}

theorem field_estimate (d : FixedRange g u) (hc : GridWarm g T)
    (z : Detailed E n (rowStep T n) T) (hη : ∀ j, |η j| ≤ 1)
    (hh : 0 < h) (hhg : h ≤ g^3) (i : Cube m) :
    let D := selectModes (to_free E)
    value D η g u T h n (emptyPacket _) ≠ 0 → value D η g u T 0 n (emptyPacket _) ≠ 0 →
    |value D η g u T h n (probe i) / value D η g u T h n (emptyPacket _) -
      value D η g u T 0 n (probe i) / value D η g u T 0 n (emptyPacket _)| ≤ 4*h/g^3 := by
  intro D ha hb
  unfold D value at ha hb ⊢
  simp only [← contact_grid z.temp z.npos,null_field] at ha hb ⊢
  have hv := tick_surface (Cube m) n
  have he := d.grid hc z hv hh hhg (field_small Prod.snd hη hh z.step)
    (standard_good _ hv) (standard_one _ _) (probe_good _ hv i) ha hb
  simpa only [vol,Finset.card_singleton,pow_one] using he

theorem grid_estimate (d : FixedRange g u) (hc : GridWarm g T)
    (ho : Function.Injective o) (ht : 0 < T) (hη : ∀ j, |η j| ≤ 1)
    (hh : 0 < h) (hhg : h ≤ g^3) (i : Cube m) :
    ∀ᶠ n in atTop, |approxMean o (cubeJ m) η g u T h (Gas.packet (probe i)) n -
      approxMean o (cubeJ m) η g u T 0 (Gas.packet (probe i)) n| ≤ 4*h/g^3 := by
  obtain ⟨E⟩ := Levels.exists_of_symm (A:=oneBody (cubeJ m)) (by
    ext i j; exact congrArg Neg.neg (cube_symm j i))
  let D := selectModes (to_free E)
  filter_upwards [detailed_grid E ht,eventual_value o cube_symm ho ht D η g u h,
    eventual_value o cube_symm ho ht D η g u 0] with n z ha hb
  rw [← value_mean ho cube_symm ht z.npos D,← value_mean ho cube_symm ht z.npos D]
  exact field_estimate d hc z hη hh hhg i ha hb

end Tied

end Reduction

end Kondo
