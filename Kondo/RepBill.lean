module

public import Kondo.RepFit
public import Kondo.RepMode
public import Kondo.CubicFilter

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open Kondo.Cubic Diffusion

variable {m : ℕ} {g u T a ℓ : ℝ} {w : Cube m → ℝ}

def thermal (m : ℕ) (g u T : ℝ) := gibbs (H (ordering _) (cubeJ m) g u) T false

def field (m : ℕ) (g u T a : ℝ) :=
  scaled (H (ordering _) (cubeJ m) g u) (ordering _) a g cubeColor (thermal m g u T)

theorem Region.shift (h : Region (cubeJ m) g u ℓ)
    (ht : 0 < T) (ht' : T ≤ g^2/160) (ha : Cell T a) (i j : Cube m) :
    |field m g u T a i j - (shifted m (g/20) a * spin cubeColor (thermal m g u T)) i j| ≤
        0.00000592 := by
  have ht0 := range_T h.pos (h.small_g.trans (by norm_num)) ht'
  exact h.fit (ordering_injective _) cube_symm (cube_bip m) cube_zero
    (fun k => (cube_abs k).le) ht ht0 ha.pos ha.small i j

/-- Local bounds entering the cubic infrared estimate at one temperature. -/
structure Response (m : ℕ) (g u T : ℝ) : Prop where
  pos : 0 < g
  small_g : g ≤ 1/2^72
  u0 : 0 ≤ u
  cap : 3*g/4 + u/2 ≤ 1
  temp : 0 < T
  cold : T ≤ g^2/160
  slow : ∀ f, dirichlet (H (ordering _) (cubeJ m) g u) (thermal m g u T) (M f) ≤
    0.094*g^2*∑ i, f i^2
  shift : ∀ {a}, Cell T a → ∀ i j : Cube m,
    |field m g u T a i j - (shifted m (g/20) a * spin cubeColor (thermal m g u T)) i j| ≤
        0.00000592

theorem Region.response (h : Region (cubeJ m) g u ℓ) (ht : 0 < T) (ht' : T ≤ g^2/160) :
    Response m g u T := by
  have ht0 := range_T h.pos (h.small_g.trans (by norm_num)) ht'
  exact ⟨h.pos,h.small_g,h.u0,by linarith only [h.small_g,h.u8],ht,ht',
    (h.mixed (ordering_injective _) cube_symm (cube_bip m) ht ht0).2.1,
    fun {_} ha => h.shift ht ht' ha⟩

theorem Response.bill (h : Response m g u T) (ha : Cell T a)
    (hc : 0.112 ≤ strength m (g/20) a)
    (hu : ∀ k : Cube m, |L (g/20) a k| ≤ 1) (k : Cube m) (hk : k ≠ 0) :
    L (g/20) a k * Diffusion.mixed (field m g u T a) (basis k) (basis k) ≤
      strength m (g/20) a/2 * (L (g/20) a k ^ 2 * magnet (thermal m g u T) k) +
        (0.4+42/Cubic.Q k) := by
  have hg := h.pos
  obtain ⟨n,hn'⟩ := ha.grid
  have hs := cube_thermal_mixed m n g u a T hg h.u0 h.cap ha.pos
    (by linarith [ha.small]) hn'
  have hb := mode (o := ordering (Cube m)) (J := cubeJ m) (η := cubeColor)
    (P := basis) (q := Cubic.Q) (v := L (g/20) a k) cube_symm (cube_bip m).1 hg h.temp h.cold
    ha.pos ha.cap hc h.slow hs (near_eigen m) k (Q_pos hk) (hu k)
  unfold field magnet thermal
  exact hb

theorem Region.bill (h : Region (cubeJ m) g u ℓ)
    (ht : 0 < T) (ht' : T ≤ g^2/160) (ha : Cell T a)
    (hc : 0.112 ≤ strength m (g/20) a)
    (hu : ∀ k : Cube m, |L (g/20) a k| ≤ 1) (k : Cube m) (hk : k ≠ 0) :
    L (g/20) a k * Diffusion.mixed (field m g u T a) (basis k) (basis k) ≤
      strength m (g/20) a/2 * (L (g/20) a k ^ 2 * magnet (thermal m g u T) k) +
        (0.4+42/Cubic.Q k) :=
  (h.response ht ht').bill ha hc hu k hk

end Rep

end Kondo
