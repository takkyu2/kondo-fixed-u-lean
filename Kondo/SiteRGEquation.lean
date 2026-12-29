module

public import Kondo.SiteRGRoot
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

def slope4 (C : I → I → ℝ) (z : I) (T : Gas.Field X → I) (r : ℝ) (x : X) :=
  grad4 C z r (twin T x true) (twin T x false)

variable (C : I → I → ℝ) (z : I) (T : Gas.Field X → I) (u : ℝ) (s : List X)

theorem product4_root (h : Skew G) (hn : s.Nodup) :
    root C z (product4 T u s G) = product4 T u s (root C z G) +
      ∑ x ∈ s.toFinset, slope4 C z T u x (product4 T u s G) := by
  induction s with
  | nil => simp [product4_nil]
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    have hk := product4_skew T u s h
    simp only [product4_cons,List.toFinset_cons,sum_insert (by simpa using hx : x ∉ s.toFinset)]
    rw [root_quartic C z _ _ _ hk (by simp [twin]) (by simp [twin]),ih hs,map_add,map_sum]
    simp_rw [slope4,quartic_grad _ _ _ _ _ _ _ hk]
    abel

theorem expand_skew (hc : ∀ x y, C y x = -C x y) :
    SkewState (expand T s dt g u φ C) := fun f =>
  product4_skew _ _ _ ((sourceData _ _ _ _).skew_build _ hc _ f)

theorem expand_root [Fintype X] (hc : ∀ x y, C y x = -C x y) (hs : Surface s) (f : Obs X) :
    let H := expand T s dt g u φ C
    root C z (H f) = ∑ x, ((sourceData T dt g φ).link C z x H f +
      slope4 C z T (dt*u) x (H f)) := by
  let D := sourceData T dt g φ
  have h := D.skew_build C hc s
  have he := LinearMap.congr_fun (D.root_build C z hc hs.1) f
  rw [LinearMap.comp_apply,LinearMap.sum_apply] at he
  have hu : s.toFinset = univ := by ext x; simp [hs.2 x]
  dsimp only [expand,LinearMap.comp_apply]
  rw [product4_root C z T _ s (h f) hs.1,he,hu,map_sum,sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  simp only [Gas.Data.link_at,map_sum,map_smul,LinearMap.comp_apply,product4_hit _ _ _ _ _ _ (h _)]
  rfl

end Reduction

end Kondo
