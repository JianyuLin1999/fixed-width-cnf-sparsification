import ConfidenceSites

/-!
# Quadratic gain on removing the singleton tests
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

theorem large_hits (hg : Covers G H) (W : Finset V) :
    Hits (G \ singles (sites G W)) (outside H (sites G W)) := by
  constructor
  · intro E he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    obtain ⟨F,hf,hs⟩ := hg.1 E h
    refine ⟨F,mem_sdiff.mpr ⟨hf,?_⟩,hs⟩
    intro ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact disjoint_left.mp h' (hs (mem_singleton_self _)) hv
  exact fun F hf => (hg.2 F (mem_sdiff.mp hf).1).1

theorem large_opt (hw : ∀ v, 0 < w v) (ho : Costly H w (Fragments.price w G))
    (W : Finset V) :
    Costly (outside H (sites G W)) w (Fragments.price w (G \ singles (sites G W))) := by
  intro A ha
  have hh := (ho _ (recover ha)).trans (union_bill hw _ _)
  unfold Fragments.price at *
  have he := sum_sdiff (sites_sub G W) (f:=fun E => ∏ v ∈ E, w v)
  linarith

theorem large_size (hb : Based H W) (hg : Covers G H)
    (hf : F ∈ G \ singles (sites G W)) : 2 ≤ F.card := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hf
  obtain ⟨hp,E,he,hs⟩ := hg.2 F hm
  by_contra! h
  have hj := card_pos.mpr hp
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show F.card = 1 by omega)
  have hv := (hb E he).2 (hs (mem_singleton_self _))
  exact hn (mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,hm⟩,rfl⟩)

omit [DecidableEq V] in
theorem gain (hw : ∀ v, 0 < w v) (hb : 1 ≤ b)
    (hs : ∀ F ∈ A, 2 ≤ F.card) :
    b^2 * Fragments.price w A ≤ Fragments.price (fun v => b*w v) A := by
  rw [Fragments.price,Fragments.price,mul_sum]
  apply sum_le_sum
  intro F hf
  rw [prod_mul_distrib, prod_const]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (hs F hf))
    (prod_nonneg fun v _ => (hw v).le)

theorem raised (hw : ∀ v, 0 < w v) (hb : 1 ≤ b) (h₀ : Based H W)
    (hg : Covers G H) (ho : Costly H (fun v => b*w v) (Fragments.price (fun v => b*w v) G)) :
    Costly (outside H (sites G W)) (fun v => b*w v)
      (b^2 * Fragments.price w (G \ singles (sites G W))) := by
  have hp : 0 < b := by linarith
  intro A ha
  exact (gain hw hb (fun _ hf => large_size h₀ hg hf)).trans
    (large_opt (fun v => mul_pos hp (hw v)) ho W A ha)

end
end Flagship.Containers.Routing.Precision
