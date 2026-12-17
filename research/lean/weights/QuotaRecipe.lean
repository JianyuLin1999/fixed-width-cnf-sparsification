import QuotaPattern

/-!
# Back substitution into the original vertices
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}
variable {area : J → Finset V} {C : Graph J}

def billSize (L q : ℝ) (n j : ℕ) := if j = cutAt L q n then 1 else j

def localTests (L q : ℝ) (pool : I → Finset V) (v : I × ℕ) :=
  (pool v.1).powersetCard (billSize L q (pool v.1).card v.2)

omit [DecidableEq I] [DecidableEq V] in
theorem local_bill (L q : ℝ) (pool : I → Finset V) (v : I × ℕ) :
    bill q (localTests L q pool v) = fare L q pool v := by
  let n := (pool v.1).card
  let k := billSize L q n v.2
  have hb : bill q (localTests L q pool v) = n.choose k * q^k := by
    calc
      _ = ∑ _ ∈ (pool v.1).powersetCard k, q^k := by
        apply sum_congr rfl
        intro S hs
        rw [Finset.prod_const,(mem_powersetCard.mp hs).2]
      _ = _ := by rw [sum_const,card_powersetCard,nsmul_eq_mul]
  rw [hb]
  simp only [fare,toll,layer,k,n,billSize]
  split <;> simp [mul_comm]

omit [DecidableEq V] in
theorem fare_pos (hq : 0 < q) (L : ℝ) (pool : I → Finset V)
    {v : I × ℕ} (hv : v ∈ keys.biUnion (menu L q pool)) :
    0 < fare L q pool v := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hv
  obtain ⟨hi,hl,hu⟩ := menu_mem.mp h
  subst i
  have hp : 0 < (pool v.1).card := lt_of_lt_of_le (Nat.succ_pos _) (hl.trans hu)
  have hj := Nat.choose_pos hu
  rw [fare,toll]
  split
  · positivity
  · rw [layer];positivity

omit [DecidableEq V] in
theorem back (hw : Based H W) (π : V → I) (L q : ℝ) :
    Rewrite H (shapes L q π W H) q (fare L q (part π W)) (fun v => part π W v.1)
      (localTests L q (part π W)) := by
  constructor
  · intro S hs
    obtain ⟨E,he,rfl⟩ := mem_image.mp hs
    constructor
    · intro v hv
      refine ⟨(local_bill _ _ _ _).le,?_⟩
      obtain ⟨o,_,rfl⟩ := mem_image.mp hv
      intro F hf
      obtain ⟨hw,hc⟩ := mem_powersetCard.mp hf
      refine ⟨card_pos.mp ?_,hw⟩
      rw [hc,billSize]
      split
      · decide
      · exact lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
    · intro u hu v hv hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact part_dis π W i j (fun hij => hne (by rw [hij]))
  · intro E he
    refine ⟨_,mem_image_of_mem _ he,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hb : billSize L q (part π W i).card (level L q π W E i) ≤ (part π E i).card := by
      unfold billSize level
      split
      · exact card_pos.mpr (part_filled.mpr hi)
      next h =>
        have := lt_of_not_ge (fun he => h (max_eq_left he))
        exact (max_eq_right this.le).le
    obtain ⟨F,hf,hc⟩ := exists_subset_card_eq hb
    exact ⟨F,mem_powersetCard.mpr ⟨hf.trans (part_mono (hw _ he).2 π i),hc⟩,
      hf.trans (filter_subset _ _)⟩

end
end Flagship.Containers.Routing.Profile
