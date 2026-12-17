import CappedSwitch

/-!
# Charging a star by the event that one of its edges is present
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


def fired (H : Graph V) (X : Finset V) := (1:ℝ) - okay H X

omit [DecidableEq V] in
theorem fired_law (W : Finset V) (a : ℝ) (H : Graph V) :
    law W a (fired H) = hit W a H := by
  have hh := law_plus W a (-1) (fun _ => 1) (okay H)
  unfold fired
  simpa only [hit,neg_one_mul,sub_eq_add_neg,law_const] using hh

theorem law_insert (hv : v ∉ W) (a : ℝ) (f : Finset V → ℝ) :
    law (insert v W) a f =
      (1-chance a) * law W a f + chance a * law W a (fun X => f (insert v X)) := by
  rw [law,op_insert hv,card_insert_of_notMem hv,pow_succ,law,law,chance,
    Real.exp_neg,odds]
  field_simp
  ring

def spokes (H : Graph V) (v : V) := H.image (fun E => E.erase v)

theorem star_chance (hv : v ∈ W) (hs : ∀ E ∈ H, v ∈ E) (a : ℝ) :
    hit W a H = chance a * hit (W.erase v) a (spokes H v) := by
  have hx : law (W.erase v) a (fired H) = 0 := by
    have hh : ∀ X ⊆ W.erase v, Legal H X :=
      fun _ he E hE h => notMem_erase v W (he (h (hs E hE)))
    unfold law op
    rw [sum_eq_zero (fun X h => by
      rw [fired,okay,if_pos (hh X (mem_powerset.mp h)),sub_self,mul_zero]),zero_div]
  have he : (fun X => fired H (insert v X)) = fired (spokes H v) := by
    funext X
    simp [fired,okay,Legal,spokes,subset_insert_iff]
  rw [←fired_law,←fired_law]
  conv_lhs => rw [←insert_erase hv,law_insert (notMem_erase v W),hx,mul_zero,zero_add,he]

theorem spoke_cover (hs : ∀ E ∈ H, v ∈ E)
    (hg : Covers G (spokes H v)) (q : ℝ) :
    ∃ B, Covers B H ∧ bill q B = q * bill q G := by
  have hh : ∀ D ∈ G, v ∉ D := by
    intro D hd
    obtain ⟨_,F,hm,he⟩ := hg.2 D hd
    obtain ⟨E,-,rfl⟩ := mem_image.mp hm
    exact fun h => notMem_erase v E (he h)
  let f := fun D : Finset V => insert v D
  refine ⟨G.image f, ⟨?_,?_⟩,?_⟩
  · intro E he
    obtain ⟨D,hd,ht⟩ := hg.1 (E.erase v) (mem_image.mpr ⟨E,he,rfl⟩)
    exact ⟨_,mem_image.mpr ⟨_,hd,rfl⟩,insert_subset_iff.mpr ⟨hs E he,
      ht.trans (erase_subset _ _)⟩⟩
  · intro F hf
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hf
    obtain ⟨_,M,hm,h⟩ := hg.2 D hd
    obtain ⟨E,he,rfl⟩ := mem_image.mp hm
    exact ⟨insert_nonempty _ _,E,he,insert_subset_iff.mpr ⟨hs E he,
      h.trans (erase_subset _ _)⟩⟩
  · have hi : Set.InjOn f G := by
      intro D hd F hf h
      simpa only [f,erase_insert (hh D hd),erase_insert (hh F hf)]
        using congrArg (fun Y : Finset V => Y.erase v) h
    rw [bill_sum,bill_sum,sum_image hi,mul_sum]
    exact sum_congr rfl fun D hd => by rw [show f D = insert v D from rfl,
      card_insert_of_notMem (hh D hd),pow_succ,mul_comm]



end
end Flagship.Containers.Routing
