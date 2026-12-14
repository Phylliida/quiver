import QuiverMutation.SimpleDesc.EvictRule
import QuiverMutation.SimpleDesc.PhaseTGen
import QuiverMutation.UGPattern

/-!
# LEVICT: the PSD test, the eviction set and pruning (`LEVICT-PROOF.md` Lemma 3.2)

* `test_spec`, `test_indef_iff`: the clear-at-7 test of a set of `S` is exact (`ok` gives the growth invariant,
  hence PSD; `indef` means not PSD) and never runs out of fuel when `F.grow > 6n`.
* `witnessSet_spec` (Lemma 3.2(a),(d)): if the residents `A` are PSD and `A ∪ {x}` is not, the eviction set `K`
  satisfies `x ∈ K ⊆ A ∪ {x}`, `G_K` not PSD, every proper subset PSD (inclusion-minimal), `K` connected
  (`comp G K x = K`), `|K| ≤ 10` (`UGPattern.pattern_lemma`), and `∅ ≠ K ∖ {x} ⊆ A`.
* `prune_spec`: pruning returns residents `A' ⊆ A` with `A' ∪ {x}` carrying a growth invariant (PSD), and never
  runs out of fuel when `F.prune > |A|`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGFinite

variable {n : ℕ}

lemma mem_toL {P : Finset (Fin n)} {l : Fin n} : l ∈ toL P ↔ l ∈ P := by simp [toL]

lemma toL_nodup (P : Finset (Fin n)) : (toL P).Nodup := (List.nodup_finRange n).filter _

lemma toL_toFinset (P : Finset (Fin n)) : (toL P).toFinset = P := by ext; simp [toL]

/-- PSD from the growth invariant (`UGPattern.psd_of_u` with `u = b`). -/
lemma psd_of_GI {c : Ctx n} (hc : CtxOK c) {P : Finset (Fin n)} {b : Vec n} (hgi : GI c P b) :
    UGStrategy.PSDon c.G P := by
  have hob := hc.obtA hgi.ok.inS
  have hM : GCM (gcmOn c.G P) := gcm_gcmOn c.gsym (fun l _ => hc.diag l) hob
  have h := UGPattern.psd_of_u (K := P) hM b (fun i hi => by have := hgi.ok.pos i hi; omega) (fun i hi => by
    have := hgi.stab i hi
    unfold gb at this
    rw [← sum_subset (subset_univ P) (fun m _ hm => by rw [hgi.ok.zero m hm, mul_zero])] at this
    refine le_of_le_of_eq this (sum_congr rfl fun m hm => ?_)
    simp [gcmOn, hi, hm])
  intro x hx; have := h x hx; rwa [Q_gcmOn c.G P hx] at this

/-- A singleton is PSD. -/
lemma psd_single {c : Ctx n} (hc : CtxOK c) (x : Fin n) : UGStrategy.PSDon c.G {x} := by
  intro v hv
  unfold Q
  rw [sum_eq_single x (fun i _ hi => sum_eq_zero fun j _ => by rw [hv i (by simpa using hi)]; ring)
    (by simp), sum_eq_single x (fun j _ hj => by rw [hv j (by simpa using hj)]; ring) (by simp), hc.diag]
  nlinarith [sq_nonneg (v x)]

/-- A witness set is not PSD. -/
lemma not_psd_of_witness {G : Mat n} {K : Finset (Fin n)} (hK : K.Nonempty) {v : Vec n} {M : ℤ}
    (hw : UGCharge.Witness G K v M) : ¬ UGStrategy.PSDon G K := by
  intro hpsd
  set w : Vec n := fun l => if l ∈ K then v l else 0 with hwdef
  have h := hpsd w (fun l hl => by simp [hwdef, hl])
  have hw0 : ∀ l, l ∉ K → w l = 0 := fun l hl => by simp [hwdef, hl]
  have e : Q G w w = ∑ j ∈ K, v j * ∑ i ∈ K, v i * G i j := by
    unfold Q
    rw [sum_comm, ← sum_subset (subset_univ K) (fun j _ hj => sum_eq_zero fun i _ => by rw [hw0 j hj]; ring)]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_subset (subset_univ K) (fun i _ hi => by rw [hw0 i hi]; ring), mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [hwdef, if_pos hi, if_pos hj]; ring
  have hlt : ∑ j ∈ K, v j * ∑ i ∈ K, v i * G i j < 0 := by
    obtain ⟨j₀, hj₀⟩ := hK
    have : ∑ j ∈ K, v j * ∑ i ∈ K, v i * G i j ≤ ∑ j ∈ K, (-1 : ℤ) := sum_le_sum fun j hj => by
      have h1 := hw.pos j hj; have h2 := hw.col j hj; nlinarith
    have hc : (0 : ℤ) < K.card := by exact_mod_cast card_pos.2 ⟨j₀, hj₀⟩
    simp at this; linarith
  linarith

/-- Insertion of a list keeps the growth invariant on `ok` (any fuel). -/
lemma insertAll_gi {c : Ctx n} (hc : CtxOK c) (F : Fuel) :
    ∀ (l : List (Fin n)) (A : Finset (Fin n)) (b : Vec n), GI c A b → (∀ i ∈ l, c.inS i) → l.Nodup →
      (∀ i ∈ l, i ∉ A) → ∀ b', c.insertAll F l A b = .ok b' → GI c (A ∪ l.toFinset) b'
  | [], A, b, hgi, _, _, _, b', h => by
    simp only [Ctx.insertAll, GO.ok.injEq] at h; subst h; simpa using hgi
  | j :: l, A, b, hgi, hl, hnd, hA, b', h => by
    have hjS := hl j (List.mem_cons_self ..)
    have hjA := hA j (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.1 hnd
    have e : A ∪ (j :: l).toFinset = insert j A ∪ l.toFinset := by
      rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
    unfold Ctx.insertAll at h
    rcases hg : growLoop c.G (insert j A) F.grow (Function.update b j 1) with b₁ | _ | _ <;> rw [hg] at h
    · rw [e]
      exact insertAll_gi hc F l (insert j A) b₁ (hgi.ins hc hjS hjA hg)
        (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hnd'.2 (fun i hi hiA => by
          rcases mem_insert.1 hiA with rfl | hiA
          · exact hnd'.1 hi
          · exact hA i (List.mem_cons_of_mem _ hi) hiA) b' h
    · simp at h
    · simp at h

/-- The PSD test gives the growth invariant on `ok` (any fuel). -/
lemma test_ok {c : Ctx n} (hc : CtxOK c) (F : EvFuel) {P : Finset (Fin n)} (hP : ∀ l ∈ P, c.inS l) {b : Vec n}
    (h : test c F P = .ok b) : GI c P b := by
  have := insertAll_gi hc F.ph (toL P) ∅ 0 (GI.empty c) (fun i hi => hP i (mem_toL.1 hi)) (toL_nodup P)
    (by simp) b h
  simpa [toL_toFinset] using this

/-- Pruning returns residents `A' ⊆ A` with a growth invariant on `A' ∪ {x}` (any fuel). -/
lemma prune_ok {c : Ctx n} (hc : CtxOK c) (F : EvFuel) {x : Fin n} (hx : c.inS x) :
    ∀ (k : ℕ) (A : Finset (Fin n)), (∀ l ∈ A, c.inS l) →
      ∀ A' b evs, prune c F x k A = .ok A' b evs → A' ⊆ A ∧ GI c (insert x A') b
  | 0, A, _, A', b, evs, h => by simp [prune] at h
  | k + 1, A, hA, A', b, evs, h => by
    have hS : ∀ l ∈ insert x A, c.inS l := fun l hl => by
      rcases mem_insert.1 hl with rfl | hl; exacts [hx, hA l hl]
    unfold prune at h
    rcases ht : test c F (insert x A) with b₀ | _ | _ <;> rw [ht] at h
    · simp only [PR.ok.injEq] at h
      obtain ⟨e1, e2, -⟩ := h; subst e1 e2
      exact ⟨subset_rfl, test_ok hc F hS ht⟩
    · simp only at h
      have hAK : A \ witnessSet c F x A ⊆ A := sdiff_subset
      rcases hp : prune c F x k (A \ witnessSet c F x A) with ⟨A'', b'', evs''⟩ | _ <;> rw [hp] at h
      · simp only [PR.ok.injEq] at h
        obtain ⟨e1, e2, -⟩ := h; subst e1 e2
        obtain ⟨h1, h2⟩ := prune_ok hc F hx k _ (fun l hl => hA l (hAK hl)) _ _ _ hp
        exact ⟨h1.trans hAK, h2⟩
      · simp at h
    · simp at h

section Test

variable {c : Ctx n} (hc : CtxOK c) {F : EvFuel} (hF : 6 * n < F.grow)
include hc hF

/-- **The PSD test** of a subset of `S`: `ok` gives the growth invariant, no `oof`, `indef` means not PSD. -/
lemma test_spec {P : Finset (Fin n)} (hP : ∀ l ∈ P, c.inS l) :
    (∀ b, test c F P = .ok b → GI c P b) ∧ test c F P ≠ .oof ∧
      (test c F P = .indef → ¬ UGStrategy.PSDon c.G P) := by
  have := insertAll_tok hc (F := F.ph) hF (toL P) ∅ 0 (GI.empty c) (fun i hi => hP i (mem_toL.1 hi))
    (toL_nodup P) (by simp)
  simpa [test, toL_toFinset] using this

lemma test_indef_iff {P : Finset (Fin n)} (hP : ∀ l ∈ P, c.inS l) :
    isIndef (test c F P) = true ↔ ¬ UGStrategy.PSDon c.G P := by
  obtain ⟨h1, h2, h3⟩ := test_spec hc hF hP
  rcases ht : test c F P with b | _ | _
  · simp only [isIndef, Bool.false_eq_true, false_iff, not_not]
    exact psd_of_GI hc (h1 b ht)
  · simp only [isIndef, true_iff]; exact h3 ht
  · exact absurd ht h2

/-- The one-pass minimization keeps an indefinite set containing `x`, and every kept listed label `u ≠ x` is
necessary. -/
lemma shrink_spec (x : Fin n) {K₀ : Finset (Fin n)} (hS : ∀ l ∈ K₀, c.inS l) :
    ∀ (ls : List (Fin n)) (K : Finset (Fin n)), K ⊆ K₀ → x ∈ K → ¬ UGStrategy.PSDon c.G K →
      shrink c F x ls K ⊆ K ∧ x ∈ shrink c F x ls K ∧ ¬ UGStrategy.PSDon c.G (shrink c F x ls K) ∧
      ∀ u ∈ ls, u ≠ x → u ∈ shrink c F x ls K → UGStrategy.PSDon c.G ((shrink c F x ls K).erase u)
  | [], K, _, hx, hK => ⟨subset_rfl, hx, hK, by simp⟩
  | l :: ls, K, hK0, hx, hK => by
    unfold shrink
    split_ifs with h
    · have hS' : ∀ m ∈ K.erase l, c.inS m := fun m hm => hS m (hK0 (mem_of_mem_erase hm))
      have hK' := (test_indef_iff hc hF hS').1 h.2
      obtain ⟨h1, h2, h3, h4⟩ := shrink_spec x hS ls (K.erase l) ((erase_subset _ _).trans hK0)
        (mem_erase.2 ⟨Ne.symm h.1, hx⟩) hK'
      refine ⟨h1.trans (erase_subset _ _), h2, h3, fun u hu hux huR => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact absurd (h1 huR) (by simp)
      · exact h4 u hu hux huR
    · obtain ⟨h1, h2, h3, h4⟩ := shrink_spec x hS ls K hK0 hx hK
      refine ⟨h1, h2, h3, fun u hu hux huR => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · have hS' : ∀ m ∈ K.erase u, c.inS m := fun m hm => hS m (hK0 (mem_of_mem_erase hm))
        have hpsd : UGStrategy.PSDon c.G (K.erase u) := by
          by_contra hn
          exact h ⟨hux, (test_indef_iff hc hF hS').2 hn⟩
        exact psd_mono (erase_subset_erase u h1) hpsd
      · exact h4 u hu hux huR

omit hc hF in
/-- A minimal indefinite set is connected: the component of any member is everything. -/
lemma comp_eq_of_minimal {K : Finset (Fin n)} {x : Fin n} (hx : x ∈ K) (hK : ¬ UGStrategy.PSDon c.G K)
    (hmin : ∀ T, T ⊆ K → T ≠ K → UGStrategy.PSDon c.G T) : Phase.comp c.G K x = K := by
  have hCK : Phase.comp c.G K x ⊆ K := Phase.comp_subset c.G K hx
  set C := Phase.comp c.G K x
  by_contra hne
  have hC := hmin C hCK hne
  have hD := hmin (K \ C) sdiff_subset (fun e => by
    have : x ∈ K \ C := by rw [e]; exact hx
    exact (mem_sdiff.1 this).2 (Phase.self_mem_comp _ _ x))
  apply hK
  intro v hv
  set a : Vec n := fun l => if l ∈ C then v l else 0
  set d : Vec n := fun l => if l ∈ C then 0 else v l
  have hv' : v = a + d := funext fun l => by simp only [a, d, Pi.add_apply]; split_ifs <;> simp
  have hcross : ∀ (u w : Vec n), (∀ l, l ∉ C → u l = 0) → (∀ l, l ∉ K \ C → w l = 0) → Q c.G u w = 0 := by
    intro u w hu hw
    unfold Q
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hi : i ∈ C
    · by_cases hj : j ∈ K \ C
      · rw [c.gsym i j, Phase.comp_sep hi (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2]; ring
      · rw [hw j hj]; ring
    · rw [hu i hi]; ring
  have ha : ∀ l, l ∉ C → a l = 0 := fun l hl => by simp [a, hl]
  have hd : ∀ l, l ∉ K \ C → d l = 0 := fun l hl => by
    simp only [d]; split_ifs with h
    · rfl
    · exact hv l (fun hlK => hl (mem_sdiff.2 ⟨hlK, h⟩))
  have hsym : Q c.G d a = Q c.G a d := by
    unfold Q; rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [c.gsym]; ring
  rw [hv', Q_add_left, Q_add_right, Q_add_right, hcross a d ha hd, hsym, hcross a d ha hd]
  have := hC a ha
  have := hD d hd
  linarith

/-- **The eviction set** (`LEVICT-PROOF.md` Lemma 3.2(a),(d)). -/
lemma witnessSet_spec {x : Fin n} {A : Finset (Fin n)} (hx : c.inS x) (hA : ∀ l ∈ A, c.inS l)
    (hpsd : UGStrategy.PSDon c.G A) (hnpsd : ¬ UGStrategy.PSDon c.G (insert x A)) :
    let K := witnessSet c F x A
    x ∈ K ∧ K ⊆ insert x A ∧ ¬ UGStrategy.PSDon c.G K ∧
      (∀ T, T ⊆ K → T ≠ K → UGStrategy.PSDon c.G T) ∧ Phase.comp c.G K x = K ∧ K.card ≤ 10 ∧
      (K.erase x).Nonempty ∧ K.erase x ⊆ A := by
  intro K
  have hS : ∀ l ∈ insert x A, c.inS l := fun l hl => by
    rcases mem_insert.1 hl with rfl | hl; exacts [hx, hA l hl]
  obtain ⟨h1, h2, h3, h4⟩ := shrink_spec hc hF x hS (toL A) (insert x A) subset_rfl (mem_insert_self _ _) hnpsd
  have hsub : K.erase x ⊆ A := fun l hl => by
    have := h1 (mem_of_mem_erase hl)
    rcases mem_insert.1 this with rfl | h
    · simp at hl
    · exact h
  have hmin : ∀ T, T ⊆ K → T ≠ K → UGStrategy.PSDon c.G T := by
    intro T hTK hne
    obtain ⟨u, huK, huT⟩ : ∃ u ∈ K, u ∉ T := by
      by_contra h; push Not at h; exact hne (Subset.antisymm hTK h)
    have hTu : T ⊆ K.erase u := fun l hl => mem_erase.2 ⟨fun e => huT (e ▸ hl), hTK hl⟩
    by_cases hux : u = x
    · subst hux; exact psd_mono (hTu.trans hsub) hpsd
    · exact psd_mono hTu (h4 u (mem_toL.2 (hsub (mem_erase.2 ⟨hux, huK⟩))) hux huK)
  have hKS : ∀ l ∈ K, c.inS l := fun l hl => hS l (h1 hl)
  refine ⟨h2, h1, h3, hmin, comp_eq_of_minimal h2 h3 hmin, ?_, ?_, hsub⟩
  · -- the pattern lemma
    have hG : GCM (gcmOn c.G K) := gcm_gcmOn c.gsym (fun l _ => hc.diag l) (hc.obtA hKS)
    have hn : ¬ UGStrategy.PSDon (gcmOn c.G K) K := fun h => h3 fun v hv => by
      have := h v hv; rwa [Q_gcmOn c.G K hv] at this
    obtain ⟨K', hK'K, hne, h10, v, hv⟩ := UGPattern.pattern_lemma hG K hn
    by_contra hbig
    have hne' : K' ≠ K := fun e => by rw [e] at h10; omega
    apply not_psd_of_witness hne hv
    intro w hw
    have := hmin K' hK'K hne' w hw
    rwa [Q_gcmOn c.G K (fun l hl => hw l (fun h => hl (hK'K h)))]
  · by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have : K = {x} := by
      ext l; constructor
      · intro hl; by_contra hlx
        have : l ∈ K.erase x := mem_erase.2 ⟨by simpa using hlx, hl⟩
        rw [hem] at this; simp at this
      · intro hl; rw [mem_singleton.1 hl]; exact h2
    apply h3
    have e : shrink c F x (toL A) (insert x A) = {x} := this
    rw [e]; exact psd_single hc x

/-- **Pruning** returns residents `A' ⊆ A` with a growth invariant on `A' ∪ {x}`; with `F.prune > |A|` it does not
run out of fuel. -/
lemma prune_spec {x : Fin n} (hx : c.inS x) :
    ∀ (k : ℕ) (A : Finset (Fin n)), (∀ l ∈ A, c.inS l) → UGStrategy.PSDon c.G A →
      (∀ A' b evs, prune c F x k A = .ok A' b evs → A' ⊆ A ∧ GI c (insert x A') b) ∧
      (A.card < k → prune c F x k A ≠ .oof)
  | 0, A, _, _ => ⟨fun A' b evs h => by simp [prune] at h, fun h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, A, hA, hpsd => by
    have hS : ∀ l ∈ insert x A, c.inS l := fun l hl => by
      rcases mem_insert.1 hl with rfl | hl; exacts [hx, hA l hl]
    obtain ⟨t1, t2, t3⟩ := test_spec hc hF hS
    unfold prune
    rcases ht : test c F (insert x A) with b | _ | _
    · simp only [PR.ok.injEq]
      exact ⟨fun A' b' evs ⟨e1, e2, _⟩ => by subst e1 e2; exact ⟨subset_rfl, t1 b ht⟩, fun _ => by simp⟩
    · simp only
      obtain ⟨-, -, -, -, -, -, hne, hsub⟩ := witnessSet_spec hc hF hx hA hpsd (t3 ht)
      set K := witnessSet c F x A
      have hAK : A \ K ⊆ A := sdiff_subset
      obtain ⟨ih1, ih2⟩ := prune_spec hx k (A \ K) (fun l hl => hA l (hAK hl)) (psd_mono hAK hpsd)
      refine ⟨fun A' b' evs h => ?_, fun hk => ?_⟩
      · rcases hp : prune c F x k (A \ K) with ⟨A'', b'', evs''⟩ | _ <;> rw [hp] at h
        · simp only [PR.ok.injEq] at h
          obtain ⟨e1, e2, -⟩ := h; subst e1 e2
          obtain ⟨h1, h2⟩ := ih1 _ _ _ hp
          exact ⟨h1.trans hAK, h2⟩
        · simp at h
      · have hlt : (A \ K).card < A.card := by
          obtain ⟨u, hu⟩ := hne
          refine card_lt_card ⟨hAK, fun h => ?_⟩
          have := h (hsub hu)
          exact (mem_sdiff.1 this).2 (mem_of_mem_erase hu)
        have := ih2 (by omega)
        rcases hp : prune c F x k (A \ K) with ⟨A'', b'', evs''⟩ | _
        · simp
        · exact absurd hp this
    · exact absurd ht t2

end Test

end QuiverMutation.SimpleDesc.Evict
