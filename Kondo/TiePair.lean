module

public import Kondo.TiePf

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub

namespace Tied

variable {I X : Type} {C D : I → I → ℝ} {x y u v : I} {R : List I}
  {A B : Gas.Field X → Gas.Field X → ℝ} {Z : List X} {i : X} {b c : Bool}
  {W Y : List (Gas.Field X)} {f : Obs X} {φ : X → ℝ} {dt g h r a : ℝ}

theorem pf_contact (hu : u ∉ R) (hv : v ∉ R) (hne : u ≠ v) :
    pf (contact u v C) (u::v::R) = pf C (u::v::R) - (1/2)*pf C R := by
  have hc (w) (hw : w ∈ R) : contact u v C u w = C u w := by
    have hn : w ≠ v := by rintro rfl; contradiction
    simp [contact,hn,hne]
  have hd : Wick.cut C u R (fun w => pf (contact u v C) (v::w)) =
      Wick.cut C u R (fun w => pf C (v::w)) := by
    apply cut_sublist
    intro w hw _
    exact pf_avoid (Or.inl (by simp [hne,show u ∉ w from fun hm => hu (hw.subset hm)]))
  rw [pf_cons,pf_cons,cut_cons,cut_cons,cut_coincide R hc,hd,pf_avoid (Or.inl hu)]
  simp [contact,hne]
  ring

theorem pf_pair_front (hc : ∀ i j, C j i = -C i j) (u v : I) (P Q : List I) :
    pf C (P++u::v::Q) = pf C (u::v::(P++Q)) := by
  have hh := pf_skew hc P [u,v] Q
  simpa [List.append_assoc,Nat.mul_comm _ 2,pow_mul] using hh

theorem pf_contact_prefix (hc : ∀ i j, C j i = -C i j) (hne : u ≠ v) {P Q : List I}
    (hu : u ∉ P++Q) (hv : v ∉ P++Q) :
    pf (contact u v C) (P++u::v::Q) =
      pf C (P++u::v::Q) - (1/2)*pf C (P++Q) := by
  rw [pf_pair_front (contact_flip hc _ _),pf_pair_front hc,pf_contact hu hv hne]

end Tied

end Reduction

end Kondo
