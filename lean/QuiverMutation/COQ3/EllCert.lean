import QuiverMutation.COQ.ProperMut
import QuiverMutation.ReflClass

/-!
# Certificates for total properness of a finite mutation class

A *certificate* lists quivers `C r` (representatives of the mutation class up to relabelling), a cyclic
ordering of each (given by a key function `key r`, i.e. the positions of the vertices), and for every
representative `r` and vertex `k`:
* an ordering `pkey r k`, wiggle equivalent to `key r` (potential `g1 r k`), in which `k` is
  linearly proper;
* a representative `t r k` and a relabelling `πf r k` with `μ_k (C r) = C (t r k) ∘ πf r k`;
* a potential `g2 r k` showing that the proper mutation of `(C r, pkey r k)` at `k` is wiggle
  equivalent to the transported ordering of `C (t r k)`.

`Cert.totallyProper`: if all checks hold, every `(C r, key r)` is totally proper, and every quiver
mutation equivalent to some `C r` is totally proper (`Cert.isTotallyProperQuiver`). All checks are
decidable statements about explicit integer data.
-/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Orderings given by keys -/

/-- The summand of the winding number for an ordering given by keys. -/
def etaK (B : Mat n) (f : Fin n → ℕ) (v w : Fin n) : ℤ :=
  (if 0 < B v w ∧ f w < f v then 1 else 0) - (if B v w < 0 ∧ f v < f w then 1 else 0)

lemma eta_eq_etaK {B : Mat n} {o : Equiv.Perm (Fin n)} {f : Fin n → ℕ}
    (h : ∀ v w, opos o v < opos o w ↔ f v < f w) (v w : Fin n) : eta B o v w = etaK B f v w := by
  unfold eta etaK; simp only [h v w, h w v]

/-- The key of `moveLast`. -/
def keyML (f : Fin n → ℕ) (k : Fin n) (v : Fin n) : ℕ := if v = k then n else f v

lemma moveLast_ofKey_iff {f : Fin n → ℕ} (hf : Function.Injective f) (k v w : Fin n) :
    opos (moveLast (ofKey f hf) k) v < opos (moveLast (ofKey f hf) k) w ↔
      keyML (fun u => (keyRank f u).val) k v < keyML (fun u => (keyRank f u).val) k w := by
  rw [moveLast_lt_iff]
  simp only [moveLastKey, keyML, opos_ofKey]

/-- A key function with values `< n` compares like the ranks. -/
lemma keyML_iff {f : Fin n → ℕ} (hf : Function.Injective f) (hlt : ∀ v, f v < n) (k v w : Fin n) :
    keyML (fun u => (keyRank f u).val) k v < keyML (fun u => (keyRank f u).val) k w ↔
      keyML f k v < keyML f k w := by
  have h1 := fun u => (keyRank f u).isLt
  have h2 : ∀ a b, (keyRank f a).val < (keyRank f b).val ↔ f a < f b := fun a b => by
    rw [← opos_ofKey f hf, ← opos_ofKey f hf]; exact opos_ofKey_lt_iff f hf a b
  unfold keyML
  by_cases hv : v = k
  · by_cases hw : w = k
    · rw [if_pos hv, if_pos hw, if_pos hv, if_pos hw]
    · rw [if_pos hv, if_neg hw, if_pos hv, if_neg hw]
      dsimp only
      have := h1 w; have := hlt w; constructor <;> intro <;> omega
  · by_cases hw : w = k
    · rw [if_neg hv, if_pos hw, if_neg hv, if_pos hw]
      dsimp only
      have := h1 v; have := hlt v; constructor <;> intro <;> omega
    · rw [if_neg hv, if_neg hw, if_neg hv, if_neg hw]; exact h2 v w

/-- Transported ordering: positions of `o.trans π.symm` are those of `o` at `π v`. -/
lemma opos_trans_symm (o π : Equiv.Perm (Fin n)) (v : Fin n) :
    opos (o.trans π.symm) v = opos o (π v) := by
  simp only [opos, Equiv.symm_trans_apply, Equiv.symm_symm]

lemma eta_relabel (B : Mat n) (o π : Equiv.Perm (Fin n)) (v w : Fin n) :
    eta (relabel π B) (o.trans π.symm) v w = eta B o (π v) (π w) := by
  simp only [eta, relabel_apply, opos_trans_symm]

lemma isLinProperAt_relabel {B : Mat n} {o : Equiv.Perm (Fin n)} (π : Equiv.Perm (Fin n)) {k : Fin n}
    (h : IsLinProperAt B o (π k)) : IsLinProperAt (relabel π B) (o.trans π.symm) k := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · rw [opos_trans_symm, opos_trans_symm]; exact h.1 _ hi
  · rw [opos_trans_symm, opos_trans_symm]; exact h.2 _ hj

lemma isPot_relabel {B : Mat n} {o o' : Equiv.Perm (Fin n)} {g : Fin n → ℤ} (π : Equiv.Perm (Fin n))
    (h : IsPot B o o' g) : IsPot (relabel π B) (o.trans π.symm) (o'.trans π.symm) (g ∘ π) := by
  intro v w hvw
  rw [eta_relabel, eta_relabel]; exact h _ _ hvw

lemma wEquiv_relabel {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} (π : Equiv.Perm (Fin n))
    (h : WEquiv B o o') : WEquiv (relabel π B) (o.trans π.symm) (o'.trans π.symm) := by
  have hB' : IsSkew (relabel π B) := fun i j => hB (π i) (π j)
  obtain ⟨g, hg⟩ := (wEquiv_iff_pot hB).1 h
  exact (wEquiv_iff_pot hB').2 ⟨_, isPot_relabel π hg⟩

lemma moveLast_relabel (o π : Equiv.Perm (Fin n)) (k : Fin n) :
    moveLast (o.trans π.symm) k = (moveLast o (π k)).trans π.symm := by
  apply eq_of_opos_iff
  intro v w
  rw [opos_trans_symm, opos_trans_symm, moveLast_lt_iff, moveLast_lt_iff]
  simp only [moveLastKey, opos_trans_symm, π.injective.eq_iff]

lemma isProperAt_of_isLinProperAt {B : Mat n} {o : Equiv.Perm (Fin n)} {k : Fin n}
    (h : IsLinProperAt B o k) : IsProperAt B o k := fun i j hi hj =>
  Or.inl ⟨h.1 i hi, h.2 j hj⟩

/-! ### Certificates -/

/-- Binary trees, for fast lookup of certificate data by index. -/
inductive BT (α : Type) where
  | leaf (a : α)
  | node (l r : BT α)

/-- Lookup: the index is read in binary, least significant bit first. -/
def BT.get {α : Type} : BT α → ℕ → α
  | leaf a, _ => a
  | node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

/-- Certificate data over an index set `ι` of representatives. -/
structure Cert (n : ℕ) (ι : Type) where
  C : ι → Mat n
  key : ι → Fin n → ℕ
  pkey : ι → Fin n → Fin n → ℕ
  g1 : ι → Fin n → Fin n → ℤ
  t : ι → Fin n → ι
  πf : ι → Fin n → Fin n → Fin n
  g2 : ι → Fin n → Fin n → ℤ

/-- The checks for one representative `r` (all decidable). -/
def CheckData (C : Mat n) (key : Fin n → ℕ) (pkey : Fin n → Fin n → ℕ) (g1 : Fin n → Fin n → ℤ)
    (Ct : Fin n → Mat n) (keyt : Fin n → Fin n → ℕ) (πf : Fin n → Fin n → Fin n)
    (g2 : Fin n → Fin n → ℤ) : Prop :=
  (∀ i j, C j i = -C i j) ∧ (∀ v w, key v = key w → v = w) ∧ (∀ v, key v < n) ∧
  ∀ k, (∀ v w, pkey k v = pkey k w → v = w) ∧ (∀ v, pkey k v < n) ∧
    (∀ v w, πf k v = πf k w → v = w) ∧
    (∀ i, 0 < C i k → pkey k i < pkey k k) ∧ (∀ j, 0 < C k j → pkey k k < pkey k j) ∧
    (∀ v w, C v w ≠ 0 → etaK C (pkey k) v w - etaK C key v w = g1 k v - g1 k w) ∧
    (∀ i j, mutate k C i j = Ct k (πf k i) (πf k j)) ∧
    (∀ v w, Ct k (πf k v) (πf k w) ≠ 0 →
      etaK (fun a b => Ct k (πf k a) (πf k b)) (fun u => keyt k (πf k u)) v w -
        etaK (fun a b => Ct k (πf k a) (πf k b)) (keyML (pkey k) k) v w = g2 k v - g2 k w)

instance (C : Mat n) (key : Fin n → ℕ) (pkey : Fin n → Fin n → ℕ) (g1 : Fin n → Fin n → ℤ)
    (Ct : Fin n → Mat n) (keyt : Fin n → Fin n → ℕ) (πf : Fin n → Fin n → Fin n)
    (g2 : Fin n → Fin n → ℤ) : Decidable (CheckData C key pkey g1 Ct keyt πf g2) := by
  unfold CheckData etaK keyML; infer_instance

/-- The checks for the representative `r` of a certificate. -/
def Cert.CheckAt {ι : Type} (c : Cert n ι) (r : ι) : Prop :=
  CheckData (c.C r) (c.key r) (c.pkey r) (c.g1 r) (fun k => c.C (c.t r k))
    (fun k => c.key (c.t r k)) (c.πf r) (c.g2 r)

instance {ι : Type} (c : Cert n ι) (r : ι) : Decidable (c.CheckAt r) := by
  unfold Cert.CheckAt; infer_instance

lemma Cert.checkAt_of {ι : Type} {c : Cert n ι} {r : ι} {C : Mat n} {key : Fin n → ℕ}
    {pk : Fin n → Fin n → ℕ} {g1 : Fin n → Fin n → ℤ} {Ct : Fin n → Mat n} {kt : Fin n → Fin n → ℕ}
    {pi : Fin n → Fin n → Fin n} {g2 : Fin n → Fin n → ℤ} (h1 : c.C r = C) (h2 : c.key r = key)
    (h3 : c.pkey r = pk) (h4 : c.g1 r = g1) (h5 : ∀ k, c.C (c.t r k) = Ct k)
    (h6 : ∀ k, c.key (c.t r k) = kt k) (h7 : c.πf r = pi) (h8 : c.g2 r = g2)
    (h : CheckData C key pk g1 Ct kt pi g2) : c.CheckAt r := by
  unfold Cert.CheckAt
  rw [h1, h2, h3, h4, h7, h8, show (fun k => c.C (c.t r k)) = Ct from funext h5,
    show (fun k => c.key (c.t r k)) = kt from funext h6]
  exact h

/-- The ordering defined by an injective key. -/
noncomputable def ordOf (f : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  if h : Function.Injective f then ofKey f h else 1

lemma ordOf_lt_iff {f : Fin n → ℕ} (hf : Function.Injective f) (v w : Fin n) :
    opos (ordOf f) v < opos (ordOf f) w ↔ f v < f w := by
  unfold ordOf; rw [dif_pos hf]; exact opos_ofKey_lt_iff f hf v w

lemma moveLast_ordOf_iff {f : Fin n → ℕ} (hf : Function.Injective f) (hlt : ∀ v, f v < n)
    (k v w : Fin n) :
    opos (moveLast (ordOf f) k) v < opos (moveLast (ordOf f) k) w ↔ keyML f k v < keyML f k w := by
  unfold ordOf; rw [dif_pos hf, moveLast_ofKey_iff hf, keyML_iff hf hlt]

/-- The permutation defined by an injective map. -/
noncomputable def permOf (f : Fin n → Fin n) : Equiv.Perm (Fin n) :=
  if h : Function.Injective f then Equiv.ofBijective f (Finite.injective_iff_bijective.1 h) else 1

lemma permOf_apply {f : Fin n → Fin n} (hf : Function.Injective f) (v : Fin n) : permOf f v = f v := by
  unfold permOf; rw [dif_pos hf]; rfl

section
variable {ι : Type} (c : Cert n ι) (hc : ∀ r, c.CheckAt r)
include hc

/-- The certified ordering of the representative `r`. -/
noncomputable def Cert.O (r : ι) : Equiv.Perm (Fin n) := ordOf (c.key r)

/-- COQs equivalent to a relabelled certified representative. -/
def Cert.S (p : Mat n × Equiv.Perm (Fin n)) : Prop :=
  ∃ r π, p.1 = relabel π (c.C r) ∧ WEquiv p.1 p.2 ((c.O r).trans π.symm)

lemma Cert.skew (r : ι) : IsSkew (c.C r) := fun i j => (hc r).1 i j

/-- The ordering `pkey r k`: wiggle equivalent to `O r`, linearly proper at `k`. -/
lemma Cert.pk (r : ι) (k : Fin n) :
    WEquiv (c.C r) (c.O r) (ordOf (c.pkey r k)) ∧ IsLinProperAt (c.C r) (ordOf (c.pkey r k)) k := by
  obtain ⟨-, hkey, -, hk⟩ := hc r
  obtain ⟨hpk, -, -, hl1, hl2, hg1, -, -⟩ := hk k
  have hki : Function.Injective (c.key r) := fun v w h => hkey v w h
  have hpi : Function.Injective (c.pkey r k) := fun v w h => hpk v w h
  unfold Cert.O
  refine ⟨(wEquiv_iff_pot (c.skew hc r)).2 ⟨c.g1 r k, fun v w hvw => ?_⟩, ?_, ?_⟩
  · rw [eta_eq_etaK (ordOf_lt_iff hpi), eta_eq_etaK (ordOf_lt_iff hki)]; exact hg1 v w hvw
  · intro i hi; rw [ordOf_lt_iff hpi]; exact hl1 i hi
  · intro j hj; rw [ordOf_lt_iff hpi]; exact hl2 j hj

/-- The mutation step of the certificate. -/
lemma Cert.mut (r : ι) (k : Fin n) :
    mutate k (c.C r) = relabel (permOf (c.πf r k)) (c.C (c.t r k)) ∧
    WEquiv (mutate k (c.C r)) (moveLast (ordOf (c.pkey r k)) k)
      ((c.O (c.t r k)).trans (permOf (c.πf r k)).symm) := by
  obtain ⟨-, -, -, hk⟩ := hc r
  obtain ⟨hpk, hplt, hπ, -, -, -, h3, h4⟩ := hk k
  obtain ⟨-, hkt, -, -⟩ := hc (c.t r k)
  have hpi : Function.Injective (c.pkey r k) := fun v w h => hpk v w h
  have hπi : Function.Injective (c.πf r k) := fun v w h => hπ v w h
  have hkti : Function.Injective (c.key (c.t r k)) := fun v w h => hkt v w h
  have heq : mutate k (c.C r) = relabel (permOf (c.πf r k)) (c.C (c.t r k)) := by
    ext i j; rw [relabel_apply, permOf_apply hπi, permOf_apply hπi]; exact h3 i j
  refine ⟨heq, (wEquiv_iff_pot (mutate_isSkew (c.skew hc r))).2 ⟨c.g2 r k, fun v w hvw => ?_⟩⟩
  have e1 : ∀ v w, opos ((c.O (c.t r k)).trans (permOf (c.πf r k)).symm) v <
      opos ((c.O (c.t r k)).trans (permOf (c.πf r k)).symm) w ↔
      c.key (c.t r k) (c.πf r k v) < c.key (c.t r k) (c.πf r k w) := fun v w => by
    rw [opos_trans_symm, opos_trans_symm, permOf_apply hπi, permOf_apply hπi]
    exact ordOf_lt_iff hkti _ _
  rw [eta_eq_etaK e1, eta_eq_etaK (moveLast_ordOf_iff hpi hplt k)]
  have hfun : mutate k (c.C r) = fun a b => c.C (c.t r k) (c.πf r k a) (c.πf r k b) := by
    ext a b; exact h3 a b
  rw [hfun] at hvw ⊢
  exact h4 v w hvw

lemma Cert.S_step {p q : Mat n × Equiv.Perm (Fin n)} (hp : c.S p) (h : PMStep p q) : c.S q := by
  obtain ⟨r, π, h1, h2⟩ := hp
  have hsk : IsSkew p.1 := by rw [h1]; exact fun i j => c.skew hc r (π i) (π j)
  cases h with
  | wig B o o' hw =>
    change IsSkew B at hsk
    exact ⟨r, π, h1, (WEquiv.symm hsk (Relation.ReflTransGen.single hw)).trans h2⟩
  | mutation B o k hk =>
    simp only at h1 h2 hsk
    subst h1
    obtain ⟨hw1, hl1⟩ := c.pk hc r (π k)
    have hw1' := wEquiv_relabel (c.skew hc r) π hw1
    have hl1' := isLinProperAt_relabel π hl1
    have h6 := fn_prop_6_4 hsk (h2.trans hw1') hk hl1'
    obtain ⟨hm1, hm2⟩ := c.mut hc r (π k)
    have hm2' := wEquiv_relabel (mutate_isSkew (c.skew hc r)) π hm2
    rw [← moveLast_relabel] at hm2'
    refine ⟨c.t r (π k), π.trans (permOf (c.πf r (π k))), ?_, ?_⟩
    · show mutate k (relabel π (c.C r)) = _
      rw [← relabel_mutate, hm1, relabel_relabel]
    · show WEquiv (mutate k (relabel π (c.C r))) (moveLast o k) _
      rw [relabel_mutate] at hm2'
      have e : ((c.O (c.t r (π k))).trans (permOf (c.πf r (π k))).symm).trans π.symm =
          (c.O (c.t r (π k))).trans (π.trans (permOf (c.πf r (π k)))).symm := by
        ext v; simp [Equiv.trans_apply, Equiv.symm_trans_apply]
      rw [e] at hm2'
      exact h6.trans hm2'

lemma Cert.S_proper {p : Mat n × Equiv.Perm (Fin n)} (hp : c.S p) : IsProperCOQ p.1 p.2 := by
  obtain ⟨r, π, h1, h2⟩ := hp
  intro k
  obtain ⟨hw1, hl1⟩ := c.pk hc r (π k)
  have hw1' := wEquiv_relabel (c.skew hc r) π hw1
  have hl1' := isLinProperAt_relabel π hl1
  rw [← h1] at hw1' hl1'
  exact ⟨_, h2.trans hw1', isProperAt_of_isLinProperAt hl1'⟩

lemma Cert.S_tp {p : Mat n × Equiv.Perm (Fin n)} (hp : c.S p) : TotallyProper p.1 p.2 := by
  intro q hq
  suffices c.S q from c.S_proper hc this
  induction hq with
  | refl => exact hp
  | tail _ hs ih => exact c.S_step hc ih hs

/-- **Certified total properness.** Every representative, with its certified ordering, is totally
proper. -/
theorem Cert.totallyProper (r : ι) : TotallyProper (c.C r) (c.O r) := by
  have : c.S (c.C r, c.O r) := ⟨r, 1, (relabel_one _).symm, by
    have : (c.O r).trans (1 : Equiv.Perm (Fin n)).symm = c.O r := by ext; simp
    rw [this]; exact WEquiv.refl _ _⟩
  exact c.S_tp hc this

lemma Cert.closed (ks : List (Fin n)) : ∀ (r : ι) (π : Equiv.Perm (Fin n)),
    ∃ r' π', mutateSeq ks (relabel π (c.C r)) = relabel π' (c.C r') := by
  induction ks with
  | nil => exact fun r π => ⟨r, π, rfl⟩
  | cons k ks ih =>
    intro r π
    obtain ⟨hm1, -⟩ := c.mut hc r (π k)
    have : mutate k (relabel π (c.C r)) = relabel (π.trans (permOf (c.πf r (π k))))
        (c.C (c.t r (π k))) := by rw [← relabel_mutate, hm1, relabel_relabel]
    simp only [mutateSeq, List.foldl_cons]
    have h := ih (c.t r (π k)) (π.trans (permOf (c.πf r (π k))))
    simp only [mutateSeq] at h
    rw [this]; exact h

lemma Cert.closed' (ks : List (Fin n)) : ∀ (B : Mat n) (r : ι) (π : Equiv.Perm (Fin n)),
    mutateSeq ks B = relabel π (c.C r) → ∃ r' π', B = relabel π' (c.C r') := by
  induction ks with
  | nil => exact fun B r π h => ⟨r, π, h⟩
  | cons k ks ih =>
    intro B r π h
    simp only [mutateSeq, List.foldl_cons] at h
    obtain ⟨r', π', h'⟩ := ih (mutate k B) r π h
    obtain ⟨r'', π'', h''⟩ := c.closed hc [k] r' π'
    refine ⟨r'', π'', ?_⟩
    rw [← mutate_mutate k B, h']
    simpa [mutateSeq] using h''

/-- **Certified total properness of the mutation class.** Every quiver mutation equivalent to a
representative is totally proper. -/
theorem Cert.isTotallyProperQuiver {B : Mat n} {r : ι} (hm : MutEquiv B (c.C r)) :
    IsTotallyProperQuiver B := by
  obtain ⟨ks, π, h⟩ := hm
  obtain ⟨r', π', hB⟩ := c.closed' hc ks B r π h
  refine ⟨(c.O r').trans π'.symm, ?_⟩
  have := c.S_tp hc (p := (B, (c.O r').trans π'.symm)) ⟨r', π', hB, WEquiv.refl _ _⟩
  exact this

end

end QuiverMutation.COQ3
