module

public import Kondo.SpreadSeed

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

variable (z : Lab V)

variable {I : Type}

def Lab.harvest (l : Pick V n) :=
  Chrono.harvest (ticks V n) (z.dt n) z.g z.u 0 (z.obs n) l

theorem Lab.reward (l : Pick V n) (W : List (Gas.Field (Slot V n))) :
    z.harvest l (fun X => pf (z.F n) (X++W)) = z.value l W := by
  have h := seed_read (s := ticks V n) (dt := z.dt n) (g := z.g) (u := z.u)
    (φ := 0) id (z.F n) W (z.obs n) l
  unfold readout at h
  simp only [List.map_id] at h
  exact h

theorem Lab.smooth (l : Pick V n) (P : I → Gas.Field (Slot V n) → ℝ) (K : I → I → ℝ)
    (Y : List I) :
    expand Sum.inl (ticks V n) (z.dt n) z.g z.u 0 (augment (z.F n) P K)
        (attach l (z.obs n)) (Y.map Sum.inr) =
      Noise.mix id (fun _ => 1) K Y (fun w => spread (z.value l) (w.map P)) := by
  let F (w : List I) (X : List (Gas.Field (Slot V n))) :=
    spread (fun u => pf (z.F n) (X++u)) (w.map P)
  have he (w : List I) : z.harvest l (F w) = spread (z.value l) (w.map P) := by
    have h := spread_line (z.harvest l) (w.map P)
      (fun u X => pf (z.F n) (X++u))
    simp_rw [z.reward] at h
    exact h.symm
  simp_rw [← he]
  rw [mix_line (z.harvest l) K Y F,← seed_read]
  apply congrArg (z.harvest l)
  exact funext fun X => pf_augment z.flip P K X Y

end Chrono

end Reduction

end Kondo
