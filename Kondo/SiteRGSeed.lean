module

public import Kondo.SiteRGExpansion

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Gas Kondo.Gas.Hub

variable {X L I M : Type} {dt u g : ℝ} {G : List I → ℝ}
  {C : I → I → ℝ} {B : L → L → ℝ} {φ : X → ℝ} {s : List X}
  {x : X} {a b : Fork I} {T : Gas.Field X → I} {f : Obs X}

def bottom (G : List (Gas.Field X) → ℝ) : Gas.State X Mark (Gas.Field X) where
  toFun f := f (blank X Mark) • G
  map_add' f h := by simp [add_smul]
  map_smul' a f := by simp [smul_smul]

def sow (G : List (Gas.Field X) → ℝ) (dt g : ℝ) (φ : X → ℝ) :
    List X → Gas.State X Mark (Gas.Field X) :=
  List.rec (motive := fun _ => Gas.State X Mark (Gas.Field X))
    (bottom G) (fun x _ E => (sourceData id dt g φ).layer x E)

/-- The physical spin-history polynomial acting on an arbitrary word test. -/
def seed (s : List X) (dt g u : ℝ) (φ : X → ℝ) (f : Obs X) :
    Weight (Gas.Field X) (Token X) :=
  fun m G => product4 id (dt*u) s (sow G dt g φ s (attach m f)) []

theorem sow_nil (G : List (Gas.Field X) → ℝ) :
    sow G dt g φ [] = bottom G := rfl

theorem sow_cons (G : List (Gas.Field X) → ℝ) :
    sow G dt g φ (x::s) = (sourceData id dt g φ).layer x (sow G dt g φ s) := rfl

def readout (T : Gas.Field X → I) (C : I → I → ℝ) (Y : List I) (W : List (Gas.Field X)) :=
  pf C (W.map T ++ Y)

theorem sow_read (T : Gas.Field X → I) (C : I → I → ℝ) (Y : List I) (f : Obs X)
    (W : List (Gas.Field X)) :
    sow (readout T C Y) dt g φ s f W =
      (sourceData T dt g φ).build C s f (W.map T ++ Y) := by
  induction s generalizing f W with
  | nil => rfl
  | cons x s ih =>
    simp only [sow_cons,Gas.Data.build_cons,Gas.Data.layer_at,LinearMap.add_apply,
      Pi.add_apply,Gas.Data.put_at,Finset.sum_apply,Pi.smul_apply,ih]
    congr 1
    apply sum_congr rfl
    intro v _
    rcases v with _|⟨a,t⟩ <;> simp [sourceData,prependPair_at,prependPair_none,ih]

end Reduction

end Kondo
