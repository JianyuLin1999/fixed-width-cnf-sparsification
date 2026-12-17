import ReuseMatch

/-!
# A strict hierarchy at every even rank and its exact cost
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

theorem price_exact (hd : 0 < d) (hk : 0 < k) (hm : 0 < m) :
    Heavy (1/(m:ℝ)) (Fintype.card (Word d)) (test d k m) ∧
    ∃ G, Covers G (test d k m) ∧ bill (1/(m:ℝ)) G = Fintype.card (Word d) := by
  let i : Fin k := ⟨0,hk⟩
  let box := fun z : Word d × Fin m => ({((left z.1,i),z.2)} : Finset (Ground d k m))
  let J := univ.image box
  have hb : Based J univ := by
    intro E he
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    exact ⟨singleton_nonempty _,subset_univ _⟩
  have he : ∀ X ⊆ (univ : Finset (Ground d k m)), Legal J X → Legal (test d k m) X := by
    intro X _ hX
    by_contra hn
    obtain ⟨E,hE,hu⟩ := (lit hm).mp hn
    obtain ⟨⟨⟨s,x⟩,a⟩,_,rfl⟩ := mem_image.mp hE
    have hx : ∃ w : Word d, onSite X (left w) := by
      cases s
      · exact ⟨x,hu _ (mem_insert_self _ _)⟩
      · exact ⟨(target (true,x) a).2,hu (target (true,x) a) (by simp [edge])⟩
    obtain ⟨w,hw⟩ := hx
    obtain ⟨⟨v,j⟩,hv,hev⟩ := mem_image.mp (one_on.mp hw i)
    change v = (left w,i) at hev
    subst v
    exact hX _ (mem_image_of_mem box (mem_univ (w,j))) (singleton_subset_iff.mpr hv)
  have hc : J.card ≤ Fintype.card (Word d)*m :=
    card_image_le.trans_eq (by rw [card_univ,Fintype.card_prod,Fintype.card_fin])
  have hp : bill (1/(m:ℝ)) J ≤ Fintype.card (Word d) := by
    rw [bill_sum]
    have hq : ∀ E ∈ J, (1/(m:ℝ))^E.card = 1/m := by
      intro E he
      obtain ⟨z,_,rfl⟩ := mem_image.mp he
      simp [box]
    rw [sum_congr rfl hq,sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
    exact_mod_cast hc
  obtain ⟨G,hg,hg'⟩ := semantic_cover (based _ hk m (arc_two no_fixed).sizes).1 hb
    (show 0 ≤ 1/(m:ℝ) by positivity) he
  have hl := floor hd k hm
  exact ⟨hl,G,hg,(hg'.trans hp).antisymm (hl G hg)⟩

theorem power (hd : 0 < d) (hk : 0 < k) (hm : 0 < m) :
    (∀ E ∈ test d k m, E.card = 2*k) ∧
    Model (test d k m) univ (d+1) (2*k) ∧
    ∀ n r, Model (test d k m) univ n r → d < n := by
  refine ⟨(based _ hk m (arc_two no_fixed).sizes).2,
    upper target_inj no_fixed hd hk hm,?_⟩
  intro n r hf
  have ne : (arcs (target (d:=d))).Nonempty :=
    ⟨_,arc_in target (false,fun _ => 0) ⟨0,hd⟩⟩
  have hc := strictly (arc_two no_fixed) (no_square d) ne hk hm hf
  rw [arc_count orient_unique] at hc
  exact lt_of_not_ge (fun h => (not_lt_of_ge (Nat.mul_le_mul_left _ h)) hc)

end
end Flagship.Containers.Routing.Reused.Hierarchy
