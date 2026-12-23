import SoftAverage

/-!
# Copies with a fixed number of new points per edge
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

/-- An injection on old vertices preserves intersections of different edges. -/
structure Patch (H : Graph V) (f : Finset V → Finset U) (r : ℕ) (e : V ↪ U) : Prop where
  size : ∀ E ∈ H, (f E).card = E.card + r
  meet : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → f E ∩ f F = (E ∩ F).map e

variable {f : Finset V → Finset U} {e : V ↪ U} {B : Graph U}

theorem Patch.inter (hp : Patch H f r e) (he : E ∈ H) (hf : F ∈ H) (hn : E ≠ F) :
    (f E ∩ f F).card = (E ∩ F).card := by rw [hp.meet _ he _ hf hn,card_map]

theorem Patch.inj (hp : Patch H f r e) (ht : Twin H) : Set.InjOn f H := by
  intro E he F hf h
  by_contra hn
  have hh := (hp.inter he hf hn).le.trans (ht.two _ he _ hf hn)
  rw [h,inter_self,hp.size _ hf] at hh
  have := ht.size _ hf
  omega

theorem Patch.twin (hp : Patch H f r e) (ht : Twin H) : Twin (H.image f) := by
  constructor
  · intro E he0
    obtain ⟨E,he,rfl⟩ := mem_image.mp he0
    rw [hp.size _ he]
    exact (ht.size _ he).trans (Nat.le_add_right ..)
  · intro E he0 F hf0 hn
    obtain ⟨E,he,rfl⟩ := mem_image.mp he0
    obtain ⟨F,hf,rfl⟩ := mem_image.mp hf0
    have h := ne_of_apply_ne f hn
    rw [hp.inter he hf h]
    exact ht.two _ he _ hf h
  · intro E he0 F hf0 S hs0 h₁ h₂ h₃ h₄
    obtain ⟨E,he,rfl⟩ := mem_image.mp he0
    obtain ⟨F,hf,rfl⟩ := mem_image.mp hf0
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hs0
    have hn := ne_of_apply_ne f h₁
    have hm := ne_of_apply_ne f h₂
    have h₅ := subset_inter (inter_subset_left (s₁:=f E) (s₂:=f F)) h₄
    rw [hp.meet _ he _ hf hn,hp.meet _ he _ hs hm,map_subset_map] at h₅
    rw [hp.inter he hf hn] at h₃
    exact congrArg f (ht.unique E he F hf S hs hn hm h₃ (h₅.trans inter_subset_right))

def pull (H : Graph V) (f : Finset V → Finset U) (B : Graph U) :=
  H.filter fun E => f E ∈ B

theorem Patch.limited (hp : Patch H f r e) (ht : Twin H) (hq : 0 < q) (hb : 0 ≤ b)
    (hl : Limited B q b) : Limited (pull H f B) q (b*(1+r)/q^r) := by
  intro E he C k hc
  obtain ⟨he,he'⟩ := mem_filter.mp he
  have hsub : C ⊆ H := fun F h => (mem_filter.mp (hc F h).1).1
  have hm : ∀ Y ∈ C.image f, Y ∈ B ∧ f E ≠ Y ∧ 2 ≤ (f E ∩ Y).card ∧ Y.card ≤ k+r := by
    intro Y hy
    obtain ⟨F,hf,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hc F hf
    rw [hp.inter he (hsub hf) h₂,hp.size _ (hsub hf)]
    exact ⟨(mem_filter.mp h₁).2,fun heq => h₂ (hp.inj ht he (hsub hf) heq),h₃,by omega⟩
  have h := hl _ he' _ _ hm
  rw [card_image_of_injOn ((hp.inj ht).mono hsub),hp.size _ he,pow_add,←mul_assoc] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hu : (1:ℝ) ≤ E.card := by exact_mod_cast (show 1 ≤ E.card from le_trans (by decide) (ht.size _ he))
  refine h.trans ?_
  rw [mul_assoc,Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α:=ℝ) r]) hb

end
end Flagship.Containers.Routing.Soft.Families
