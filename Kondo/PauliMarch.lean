module

public import Kondo.PauliRead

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
  {C U R : GridR m n} {V P Q : GridV m n}
  {D : Cube m → Cube m → ℝ}

open Kondo.Gas

abbrev GridObs (m n : ℕ) := VertexPoly (MeshBox m n)
abbrev GridWeight (m n : ℕ) := Weight (Place m n) (Marked m n)

def SourceWeight (E : Levels (oneBody (cubeJ m))) (dt T g u : ℝ) (W : GridWeight m n) :=
  Effective W dt (start E n dt T) (identityRow _) (start E n dt T) (interaction g u)

def MovingPair (E : Levels (oneBody (cubeJ m))) (dt T q g u s : ℝ) (V : GridV m n)
    (R : GridR m n) (x : MeshBox m n) (a : Dir) :=
  16 ≤ q*s → ∃ Z : GridObs m n, PairBound q s Z ∧
    ∀ W, SourceWeight E dt T g u W →
      Effective W dt (start E n dt T) R (stage E n dt T s) V ∧
      PairRead W (tagSeed W (pauliPair x a)) (start E n dt T) R (stage E n dt T s) a Z

theorem pair_earlier (hs : 0 < s) (hq : 0 < q) (h : 16 ≤ q*descend s) :
    16 ≤ q*s := h.trans (mul_le_mul_of_nonneg_left (descend_le hs) hq.le)

theorem March.moving_pair (h : March E dt T q δ g u s V R) (z : Detailed E n dt T)
    (x : MeshBox m n) (a : Dir) : MovingPair E dt T q g u s V R x a := by
  apply h.steps (fun s V R => MovingPair E dt T q g u s V R x a)
  · intro P Q k hc
    have hq := k.level.account
    obtain ⟨Z,hz,he⟩ := k.pair (pair_start hq x a) (pair_earlier zero_lt_one hq hc)
    refine ⟨Z,hz,?_⟩
    intro W hw
    unfold SourceWeight at hw
    have hd := uv_split E n dt T (descend 1)
    have heff := Effective.pass hw hd k.full.odd k.full.exactness
    have hr := (PairRead.initial W (start E n dt T) x a).pass hw hd
      (fun d => (mirror_microscopic E dt T d).entry g u) he
    have hi : mult (identityRow (Place m n)) (identityRow _) = identityRow _ := by
      funext i j; simp [mult,identityRow]
    rw [hi] at heff hr
    exact ⟨heff,hr⟩
  intro t W H P Q hv k ih hc
  have hs := k.level.scale
  have hp := pair_earlier hs k.level.account hc
  obtain ⟨A,ha,hr⟩ := ih hp
  obtain ⟨B,hb,he⟩ := k.pair ha hp
  refine ⟨B,hb,?_⟩
  intro L hl
  obtain ⟨hw,hA⟩ := hr _ hl
  have hd := grid_split z hs (descend t)
  exact ⟨hw.pass hd k.full.odd k.full.exactness,
    hA.pass hw hd (fun d => (mirror_microscopic E dt T d).fits hv.2 hs) he⟩

end Reduction

end Kondo
