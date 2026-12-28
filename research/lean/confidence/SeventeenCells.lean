import SeventeenFees

/-!
# Orienting three partitions into triples
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

theorem SixChoice.cell_cut (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i))
    (ha : RowAt f Q A) (hb : RowAt f Q B) (hr : RowAt f Q R)
    (he : A.card = 3) (hf : B.card = 3) (hg : R.card = 3)
    (hab : A ≠ B) (har : A ≠ R) (hbr : B ≠ R)
    (hat : A ≠ Q \ R) (hbt : B ≠ Q \ R) (hc : (A ∩ B).card = 2) :
    ∃ x ∈ A ∩ B, ∃ y ∈ A ∩ B, x ∈ R ∧ y ∈ Q \ R ∧ x ≠ y := by
  obtain ⟨x,y,hne,hp⟩ := card_eq_two.mp hc
  have hx : x ∈ A ∩ B := by rw [hp]; simp
  have hy : y ∈ A ∩ B := by rw [hp]; simp
  have h1 := a.no_twins ho ha hb hr he hf hg hab har hbr hx hy
  have h2 := a.no_twins ho ha hb (a.opposite ho hr hg) he hf
    (by rw [card_sdiff_of_subset hr.sub.1,a.size,hg]) hab hat hbt hx hy
  by_cases ht : x ∈ R
  · exact ⟨x,hx,y,hy,ht,mem_sdiff.mpr ⟨ha.sub.1 (mem_inter.mp hy).1,fun h => h1 ht h hne⟩,hne⟩
  have htx : x ∈ Q \ R := mem_sdiff.mpr ⟨ha.sub.1 (mem_inter.mp hx).1,ht⟩
  exact ⟨y,hy,x,hx,by_contra fun h => h2 htx
    (mem_sdiff.mpr ⟨ha.sub.1 (mem_inter.mp hy).1,h⟩) hne,htx,hne.symm⟩

theorem triple_eq {x y z : I} (he : A.card = 3) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : A = {x,y,z} := by
  have hs : ({x,y,z} : Finset I) ⊆ A :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  exact (eq_of_subset_of_card_le hs (by simp [he,hxy,hxz,hyz])).symm

theorem sdiff_flip (ha : A ⊆ Q) (_hb : B ⊆ Q) (h : A ≠ Q \ B) : Q \ A ≠ B := by
  intro he
  apply h
  rw [←he,Finset.sdiff_sdiff_eq_self ha]

theorem sdiff_distinct (ha : A ⊆ Q) (hb : B ⊆ Q) (h : A ≠ B) : Q \ A ≠ Q \ B := by
  intro he
  have hh := congrArg (fun S => Q \ S) he
  simp only [Finset.sdiff_sdiff_eq_self ha,Finset.sdiff_sdiff_eq_self hb] at hh
  exact h hh

theorem SixChoice.third_position (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i))
    (ha : RowAt f Q A) (hb : RowAt f Q B) (hr : RowAt f Q R)
    (he : A.card = 3) (hf : B.card = 3) (hg : R.card = 3)
    (har : A ≠ R) (hbr : B ≠ R) (hat : A ≠ Q \ R) (hbt : B ≠ Q \ R)
    (hc : (A ∩ B).card = 2) (hd : ((Q \ A) ∩ (Q \ B)).card = 2)
    (hca : i ∈ A) (hcb : i ∉ B) (hcr : i ∈ R) (hda : j ∉ A) (hdb : j ∈ B) : False := by
  have hab : A ≠ B := fun h => hcb (h ▸ hca)
  have ha' := a.opposite ho ha he
  have hb' := a.opposite ho hb hf
  have hr' := a.opposite ho hr hg
  have he' : (Q \ A).card = 3 := by rw [card_sdiff_of_subset ha.sub.1,a.size,he]
  have hf' : (Q \ B).card = 3 := by rw [card_sdiff_of_subset hb.sub.1,a.size,hf]
  have hg' : (Q \ R).card = 3 := by rw [card_sdiff_of_subset hr.sub.1,a.size,hg]
  obtain ⟨x,hx,y,hy,hxr,hyr,hxy⟩ := a.cell_cut ho ha hb hr he hf hg hab har hbr hat hbt hc
  obtain ⟨u,hu,v,hv,hur,hvr,huv⟩ := a.cell_cut ho ha' hb' hr he' hf' hg
    (sdiff_distinct ha.sub.1 hb.sub.1 hab) (sdiff_flip ha.sub.1 hr.sub.1 hat)
    (sdiff_flip hb.sub.1 hr.sub.1 hbt) (sdiff_distinct ha.sub.1 hr.sub.1 har)
    (sdiff_distinct hb.sub.1 hr.sub.1 hbr) hd
  obtain ⟨hxa,hxb⟩ := mem_inter.mp hx
  obtain ⟨hya,hyb⟩ := mem_inter.mp hy
  obtain ⟨hua,hub⟩ := mem_inter.mp hu
  obtain ⟨hva,hvb⟩ := mem_inter.mp hv
  have nxu : x ≠ u := fun h => (mem_sdiff.mp hua).2 (h ▸ hxa)
  have nyv : y ≠ v := fun h => (mem_sdiff.mp hva).2 (h ▸ hya)
  have nxi : x ≠ i := fun h => hcb (h ▸ hxb)
  have nyi : y ≠ i := fun h => hcb (h ▸ hyb)
  have nxj : x ≠ j := fun h => hda (h ▸ hxa)
  have nyj : y ≠ j := fun h => hda (h ▸ hya)
  have nui : u ≠ i := fun h => (mem_sdiff.mp hua).2 (h.symm ▸ hca)
  have nvi : v ≠ i := fun h => (mem_sdiff.mp hva).2 (h.symm ▸ hca)
  have nuj : u ≠ j := fun h => (mem_sdiff.mp hub).2 (h.symm ▸ hdb)
  have nvj : v ≠ j := fun h => (mem_sdiff.mp hvb).2 (h.symm ▸ hdb)
  have nij : i ≠ j := fun h => hda (h ▸ hca)
  have er := triple_eq hg hxr hur hcr nxu nxi nui
  have hjr : j ∈ Q \ R := mem_sdiff.mpr ⟨hb.sub.1 hdb,by rw [er]; simp [nxj.symm,nuj.symm,nij.symm]⟩
  have hj : j ∈ Q \ A := mem_sdiff.mpr ⟨hb.sub.1 hdb,hda⟩
  have hi : i ∈ Q \ B := mem_sdiff.mpr ⟨ha.sub.1 hca,hcb⟩
  have ea := triple_eq he hxa hya hca hxy nxi nyi
  have eb := triple_eq hf hxb hyb hdb hxy nxj nyj
  have ea' := triple_eq he' hua hva hj huv nuj nvj
  have eb' := triple_eq hf' hub hvb hi huv nui nvi
  have er' := triple_eq hg' hyr hvr hjr nyv nyj nvj
  apply a.six_positions ho x y u v i j
  · rwa [←ea']
  · rw [←ea',Finset.sdiff_sdiff_eq_self ha.sub.1]; exact hya
  · rw [←ea',Finset.sdiff_sdiff_eq_self ha.sub.1]; exact hca
  · rwa [←ea]
  · rw [←ea]; exact hua
  · rw [←ea]; exact hj
  · rwa [←eb']
  · rw [←eb',Finset.sdiff_sdiff_eq_self hb.sub.1]; exact hxb
  · rw [←eb',Finset.sdiff_sdiff_eq_self hb.sub.1]; exact hdb
  · rwa [←eb]
  · rw [←eb]; exact hvb
  · rw [←eb]; exact hi
  · rwa [←er']
  · rw [←er',Finset.sdiff_sdiff_eq_self hr.sub.1]; exact hxr
  · rw [←er',Finset.sdiff_sdiff_eq_self hr.sub.1]; exact hur
  · rwa [←er]
  · rw [←er]; exact hyr
  · rw [←er]; exact hvr

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
