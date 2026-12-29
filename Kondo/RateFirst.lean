module

public import Kondo.RateScale
public import Kondo.TableClock

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t r p q e a u g : ℝ} {E : Levels (oneBody (cubeJ m))}

theorem ranges_zero (e dt : ℝ) (o : Bool) (x : MeshBox m n) (t v y : Bool) :
    ranges dt e (o,x,t) (v,x,y) = 0 := by
  simp [ranges,liftedDist,meshDist_diag]

theorem source_allowed (m n : ℕ) (dt : ℝ) (hq : 0 < q) (hg : |g| * q ≤ 1/2^64)
    (hu : |u| ≤ 1/2^80) :
    Localized (interaction (X:=MeshBox m n) g u) (ranges dt (tariff 1)) q
      (highPrice 1) (allowance 1) := by
  intro i
  refine (source_cost (ranges_zero _ _) (by norm_num [highPrice,amp]) hq g u i).trans ?_
  norm_num [highPrice,amp,allowance]
  linarith only [hg,hu]

theorem integrate_first (z : Detailed E n dt T) (hq : 0 < q)
    (hg : |g| * q ≤ 1/2^64) (hu : |u| ≤ 1/2^80) :
    ∃ Q : Place m n → VertexPoly (MeshBox m n),
      Localized Q (ranges dt (tariff 1)) q (lowPrice 1) (allowance 1) ∧
      ∀ (φ : MeshBox m n → ℝ) (f : Gas.Obs (MeshBox m n)),
        Effective (seed (Gas.ticks (Cube m) n) dt g u φ f) dt (start E n dt T)
          (identityRow _) (stage E n dt T (descend 1)) Q := by
  have hv := source_allowed m n dt hq hg hu
  have hp := uv_allowed z hq hv
  have ho := interaction_odd (X:=MeshBox m n) g u
  obtain ⟨Q,hq',he,hb⟩ := hp.map (ranges_travel z.step (by norm_num [tariff])) ho ho
  refine ⟨Q,fun i => (hb i).trans ?_,?_⟩
  · rw [show (36:ℝ)+220 = highPrice 1 by norm_num [highPrice,amp]]
    exact hv i
  intro φ f
  have hz := effective_seed (F:=start E n dt T) (packet_flip _ _)
    (Gas.tick_surface (Cube m) n) dt g u φ f
  have h := hz.pass (uv_split E n dt T (descend 1)) hq' he
  convert h using 1
  · funext i j
    simp [mult,identityRow]
  funext i
  simp [push,identityRow,ite_smul]

end Reduction

end Kondo
