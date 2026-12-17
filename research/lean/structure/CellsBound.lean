import CellsBalance

/-!
# Any subfamily passing the one-point test has a cover much cheaper than the whole
-/
namespace Flagship.Containers.Routing.Cross.Dense.Cells
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r t n d : ℕ} {q p a b : ℝ}

variable {f : Row B V} {R : J → Row B V}


omit [Fintype B] [DecidableEq B] [DecidableEq J] in
theorem merge (hA : A ⊆ allRows R H) {L : J → Graph V}
    (hh : ∀ i, Covers (L i) (A ∩ group (R i) H)) :
    Covers (univ.biUnion L) A := by
  constructor
  · intro E he
    obtain ⟨i,hi⟩ := all_mem.mp (hA he)
    obtain ⟨P,hp,h⟩ := (hh i).1 _ (mem_inter.mpr ⟨he,hi⟩)
    exact ⟨P,mem_biUnion.mpr ⟨i,mem_univ _,hp⟩,h⟩
  · intro P hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨h,E,he,h'⟩ := (hh i).2 _ hi
    exact ⟨h,E,(mem_inter.mp he).1,h'⟩

omit [DecidableEq B] [DecidableEq J] in
theorem short_row (hf : Blocks f) (hk : 0 < k) (hr : ∀ G ∈ H, G.card = k)
    (ha : ChainOnEdges A) (p : ℝ) :
    ∃ C, Covers C (A ∩ group f H) ∧ (2*(k:ℝ)) * bill p C ≤ (2*Fintype.card B:ℝ)*p^2 := by
  have hh : NoOne (A ∩ group f H) := fun E he F hf' =>
    row_no_one hf H E (mem_inter.mp he).2 F (mem_inter.mp hf').2
  have h0 : ∀ E ∈ A ∩ group f H, E ⊆ site f ∧ 2*k ≤ E.card := by
    intro E he
    have hm := (mem_inter.mp he).2
    refine ⟨inside hm,?_⟩
    obtain ⟨G,hg,rfl⟩ := mem_image.mp hm
    rw [lift_card hf,hr _ hg]
  obtain ⟨C,hc,he,hm⟩ := pairs (by positivity) (ha.smaller inter_subset_left) hh h0
  refine ⟨C,hc,?_⟩
  rw [site_card hf] at hm
  rw [bill_sum,sum_congr rfl (fun S hs => congrArg (p^·) (he S hs)),sum_const,
    nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (sq_nonneg p)

omit [DecidableEq J] in
theorem join_prices (hp : 0 ≤ p) (L : J → Graph V) :
    bill p (univ.biUnion L) ≤ ∑ i, bill p (L i) := by
  simp only [bill_sum]
  have hh := pay_by_decoding (univ.biUnion L) (univ.sigma L) (fun E => p^E.card)
    (fun z => p^z.2.card) (fun z => z.2) (fun _ _ => by positivity)
  rw [sum_sigma] at hh
  apply hh
  intro E he
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp he
  exact ⟨⟨i,E⟩,mem_sigma.mpr ⟨hi,hm⟩,rfl,le_rfl⟩

variable [Fintype V]

omit [DecidableEq B] [DecidableEq J] in
theorem old (hn : Network R m) (hk : 0 < k) (hr : ∀ G ∈ H, G.card = k)
    (ha : ChainOnEdges A) (hA : A ⊆ allRows R H) (hp : 0 ≤ p) :
    ∃ C, Covers C A ∧ (2*(k:ℝ))*bill p C ≤ Fintype.card V * (m:ℝ)*p^2 := by
  choose L hc he using (fun i => short_row (hn.1 i) hk hr ha p)
  refine ⟨_,merge hA hc,?_⟩
  apply (mul_le_mul_of_nonneg_left (join_prices hp L) (by positivity : 0 ≤ 2*(k:ℝ))).trans
  rw [←point_count hn,mul_assoc (Fintype.card J:ℝ),←nsmul_eq_mul,←card_univ,←sum_const,mul_sum]
  exact sum_le_sum fun i _ => he i

theorem inflated (hn : Network R m) (hk : 3 ≤ k) (hH : regular H k univ)
    (hx : Exposed A ∨ ChainOnEdges A) (hA : A ⊆ allRows R H)
    (hq : 0 < q) (hm : m*q = 1) (hb : 0 ≤ b) :
    ∃ C, Covers C A ∧ (2*(k:ℝ))*bill (b*q) C ≤ b^2*q*Fintype.card V := by
  have hr := fun G hg => (hH.2 G hg).2
  have ha : ChainOnEdges A := by
    rcases hx with h|h
    · exact ((partners hn hH.1).sub hA).chain
        (fun E he => by rw [size_all hn hr (hA he)]; omega) h
    · exact h
  obtain ⟨C,hc,he⟩ := old hn (by omega) hr ha hA (mul_nonneg hb hq.le)
  exact ⟨C,hc,he.trans_eq (by
    rw [show Fintype.card V*(m:ℝ)*(b*q)^2 =
      (m*q)*(b^2*q*Fintype.card V) by ring,hm,one_mul])⟩

end
end Flagship.Containers.Routing.Cross.Dense.Cells
