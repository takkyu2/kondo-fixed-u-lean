module

public import Kondo.GaugePair
public import Kondo.GaugeCalc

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

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
variable {p : GaugeMap (Fin n)} {b : GaugeMap (Cube m)}
  {e : GaugeMap (MeshBox m n)} {r : Bool}

namespace GaugeMap

def halfLine (n : ℕ) (dt T e : ℝ) := halfShift dt (line n dt T e)

theorem centered_modal (E : Levels (oneBody (cubeJ m))) (n : ℕ) (dt T : ℝ) :
    centered E n dt T = modal E (fun k => halfLine n dt T (E.e k)) := by
  rw [centered,halfShift,actual,← modal_one E,modal_smul,modal_add]
  rfl

structure Proper (e : GaugeMap (MeshBox m n)) (r : Bool)
    (E : Levels (oneBody (cubeJ m))) (dt T : ℝ) : Prop where
  distance : ∀ i j, meshDist dt (e.perm i) (e.perm j) = meshDist dt i j
  energy : e.Matches (omega m n dt) (omega m n dt)
  free : e.Matches (centered E n dt T) (signBit r • centered E n dt T)

theorem proper_of (E : Levels (oneBody (cubeJ m)))
    (hp : ∀ i j, cycleDist dt (p.perm i) (p.perm j) = cycleDist dt i j)
    (hb : ∀ i j, cubeDist (b.perm i) (b.perm j) = cubeDist i j)
    (hl : p.Matches (lap n dt) (lap n dt))
    (hs : b.Matches (oneBody (cubeJ m)) (signBit r • oneBody (cubeJ m)))
    (hf : ∀ z, p.Matches (halfLine n dt T z) (signBit r • halfLine n dt T (signBit r*z))) :
    (p.pair b).Proper r E dt T := by
  refine ⟨fun i j => congrArg₂ (· + ·) (hp i.1 j.1) (hb i.2 j.2),
    hl.merge (hs.double (sign_square r)),?_⟩
  rw [centered_modal]
  rintro ⟨i,x⟩ ⟨j,y⟩
  simp only [modal,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,pair,Equiv.prodCongr_apply,
    Prod.map_apply]
  rw [hs.spectral E (fun z => halfLine n dt T z (p.perm i) (p.perm j)) x y]
  simp only [hf _ i j,Matrix.smul_apply,smul_eq_mul,← mul_assoc,sign_square,one_mul,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

end GaugeMap

end Reduction

end Kondo
