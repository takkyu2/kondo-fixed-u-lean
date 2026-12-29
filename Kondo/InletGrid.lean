module

public import Kondo.InletRoot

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

variable {κ : ℝ}

open Kondo.Gas Kondo.Gas.Hub Kondo.DOS

open Tied

variable {m n : ℕ} {g u T h : ℝ} {η : Cube m → ℝ} {o : Cube m → ℕ}
  {E : Levels (oneBody (cubeJ m))}

theorem field_estimate (d : FixedRange g u) (hc : Curie.Accuracy g T κ)
    (z : Detailed E n (rowStep T n) T) (hη : ∀ j, |η j| ≤ 1)
    (hh : 0 < h) (hhg : h ≤ 2^23*g*T) (i : Cube m) :
    let D := selectModes (to_free E)
    Tied.value D η g u T h n (emptyPacket _) ≠ 0 → Tied.value D η g u T 0 n (emptyPacket _) ≠ 0 →
    |(Tied.value D η g u T h n (probe i) / Tied.value D η g u T h n (emptyPacket _) -
      Tied.value D η g u T 0 n (probe i) / Tied.value D η g u T 0 n (emptyPacket _))/2 -
        h*η i/(4*T)| ≤ h/T*((h + κ*g^2)/T) := by
  intro D ha hb
  unfold D Tied.value at ha hb ⊢
  simp only [← contact_grid z.temp z.npos,null_field] at ha hb ⊢
  have hv := tick_surface (Cube m) n
  exact grid d hc z hv hη hh hhg i rfl rfl rfl ha hb

end Curie

end Reduction

end Kondo
