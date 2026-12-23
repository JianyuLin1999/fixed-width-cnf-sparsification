import KeepCentres
import KeepTrim
import KeepWeightedStar

/-!
# All maximizers at prescribed positive vertex parameters
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem before_centres (hb : Based H W) (hn : 3 ≤ W.card) (hz : ∀ v, 0 < z v)
    (hp : Valid p) (hp' : ∀ v, 0 < p v) (hw : ∀ v, 0 < w v)
    (ha : boundAt W (fun v => z v * p v) a) :
    gap H W z p w ≤ fanSum H W z (fun v => z v * p v) (fun v => w v * p v) ∧
    fanSum H W z (fun v => z v * p v) (fun v => w v * p v) ≤ a * cubic H W z p w := by
  rw [leading]
  exact ⟨(sandwich hb (fun v => (hz v).le) hp (fun v => (hw v).le)
    (fun _ => le_rfl) (free_scale hp H)).2,centres H hn (fun v => (hz v).le)
      (fun v => mul_pos (hz v) (hp' v)) (fun v => (mul_pos (hw v) (hp' v)).le) ha⟩

theorem prescribed (hb : Based H W) (hn : 3 ≤ W.card) (hz : ∀ v, 0 < z v)
    (hp : Valid p) (hp' : ∀ v, 0 < p v) (hw : ∀ v, 0 < w v)
    (ha : boundAt W (fun v => z v * p v) a) (hc : 0 < cubic H W z p w) :
    gap H W z p w / cubic H W z p w ≤ a ∧
    (gap H W z p w / cubic H W z p w = a ↔
      ∃ u ∈ W, trim H = spokes u (W.erase u) ∧ leafFactor (fun v => z v * p v) (W.erase u) = a) := by
  obtain ⟨h₁,h₂⟩ := before_centres hb hn hz hp hp' hw ha
  refine ⟨(div_le_iff₀ hc).mpr (h₁.trans h₂),?_,?_⟩
  · intro he
    have hh := le_antisymm h₂ (le_trans ((div_eq_iff hc.ne').mp he).ge h₁)
    rw [leading] at hh hc
    exact chosen hb hn hz (fun v => mul_pos (hz v) (hp' v))
      (fun v => mul_pos (hw v) (hp' v)) ha hc hh
  rintro ⟨u,hu,he,rfl⟩
  rw [←gap_trimmed hb,←cubic_trimmed H,he]
  exact (star_attains hu hn hz hp hp' hw).2

theorem best_centre (hn : 3 ≤ W.card) (q : V → ℝ) :
    ∃ u ∈ W, boundAt W q (leafFactor q (W.erase u)) :=
  exists_max_image W (fun v => leafFactor q (W.erase v)) (card_pos.mp (by omega))

end
end Flagship.Containers.Routing.Persistence
