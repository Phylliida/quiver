import QuiverMutation.COQ3.Ell.E7T

/-! Certificate checks, type `E7^(1,1)`, representatives 200–224 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e7Ct_200 : Fin 9 → Mat 9 := ![e7C_342, e7C_343, e7C_225, e7C_208, e7C_203, e7C_196, e7C_344, e7C_296, e7C_102]
def e7Kt_200 : Fin 9 → Fin 9 → ℕ := ![e7K_342, e7K_343, e7K_225, e7K_208, e7K_203, e7K_196, e7K_344, e7K_296, e7K_102]
theorem e7ok_200 : CheckData e7C_200 e7K_200 e7P_200 e7G_200 e7Ct_200 e7Kt_200 e7Q_200 e7H_200 := by
  decide +kernel
theorem e7ca_200 : e7cert.CheckAt ⟨200, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_200
def e7Ct_201 : Fin 9 → Mat 9 := ![e7C_345, e7C_331, e7C_199, e7C_103, e7C_106, e7C_103, e7C_199, e7C_331, e7C_346]
def e7Kt_201 : Fin 9 → Fin 9 → ℕ := ![e7K_345, e7K_331, e7K_199, e7K_103, e7K_106, e7K_103, e7K_199, e7K_331, e7K_346]
theorem e7ok_201 : CheckData e7C_201 e7K_201 e7P_201 e7G_201 e7Ct_201 e7Kt_201 e7Q_201 e7H_201 := by
  decide +kernel
theorem e7ca_201 : e7cert.CheckAt ⟨201, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_201
def e7Ct_202 : Fin 9 → Mat 9 := ![e7C_119, e7C_231, e7C_104, e7C_113, e7C_347, e7C_151, e7C_277, e7C_259, e7C_212]
def e7Kt_202 : Fin 9 → Fin 9 → ℕ := ![e7K_119, e7K_231, e7K_104, e7K_113, e7K_347, e7K_151, e7K_277, e7K_259, e7K_212]
theorem e7ok_202 : CheckData e7C_202 e7K_202 e7P_202 e7G_202 e7Ct_202 e7Kt_202 e7Q_202 e7H_202 := by
  decide +kernel
theorem e7ca_202 : e7cert.CheckAt ⟨202, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_202
def e7Ct_203 : Fin 9 → Mat 9 := ![e7C_198, e7C_232, e7C_347, e7C_348, e7C_104, e7C_200, e7C_349, e7C_314, e7C_350]
def e7Kt_203 : Fin 9 → Fin 9 → ℕ := ![e7K_198, e7K_232, e7K_347, e7K_348, e7K_104, e7K_200, e7K_349, e7K_314, e7K_350]
theorem e7ok_203 : CheckData e7C_203 e7K_203 e7P_203 e7G_203 e7Ct_203 e7Kt_203 e7Q_203 e7H_203 := by
  decide +kernel
theorem e7ca_203 : e7cert.CheckAt ⟨203, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_203
def e7Ct_204 : Fin 9 → Mat 9 := ![e7C_105, e7C_233, e7C_277, e7C_154, e7C_349, e7C_206, e7C_104, e7C_351, e7C_279]
def e7Kt_204 : Fin 9 → Fin 9 → ℕ := ![e7K_105, e7K_233, e7K_277, e7K_154, e7K_349, e7K_206, e7K_104, e7K_351, e7K_279]
theorem e7ok_204 : CheckData e7C_204 e7K_204 e7P_204 e7G_204 e7Ct_204 e7Kt_204 e7Q_204 e7H_204 := by
  decide +kernel
theorem e7ca_204 : e7cert.CheckAt ⟨204, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_204
def e7Ct_205 : Fin 9 → Mat 9 := ![e7C_351, e7C_332, e7C_221, e7C_111, e7C_340, e7C_195, e7C_154, e7C_105, e7C_351]
def e7Kt_205 : Fin 9 → Fin 9 → ℕ := ![e7K_351, e7K_332, e7K_221, e7K_111, e7K_340, e7K_195, e7K_154, e7K_105, e7K_351]
theorem e7ok_205 : CheckData e7C_205 e7K_205 e7P_205 e7G_205 e7Ct_205 e7Kt_205 e7Q_205 e7H_205 := by
  decide +kernel
theorem e7ca_205 : e7cert.CheckAt ⟨205, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_205
def e7Ct_206 : Fin 9 → Mat 9 := ![e7C_279, e7C_352, e7C_230, e7C_195, e7C_353, e7C_207, e7C_204, e7C_354, e7C_105]
def e7Kt_206 : Fin 9 → Fin 9 → ℕ := ![e7K_279, e7K_352, e7K_230, e7K_195, e7K_353, e7K_207, e7K_204, e7K_354, e7K_105]
theorem e7ok_206 : CheckData e7C_206 e7K_206 e7P_206 e7G_206 e7Ct_206 e7Kt_206 e7Q_206 e7H_206 := by
  decide +kernel
theorem e7ca_206 : e7cert.CheckAt ⟨206, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_206
def e7Ct_207 : Fin 9 → Mat 9 := ![e7C_106, e7C_206, e7C_206, e7C_106, e7C_355, e7C_106, e7C_206, e7C_206, e7C_106]
def e7Kt_207 : Fin 9 → Fin 9 → ℕ := ![e7K_106, e7K_206, e7K_206, e7K_106, e7K_355, e7K_106, e7K_206, e7K_206, e7K_106]
theorem e7ok_207 : CheckData e7C_207 e7K_207 e7P_207 e7G_207 e7Ct_207 e7Kt_207 e7Q_207 e7H_207 := by
  decide +kernel
theorem e7ca_207 : e7cert.CheckAt ⟨207, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_207
def e7Ct_208 : Fin 9 → Mat 9 := ![e7C_198, e7C_356, e7C_234, e7C_107, e7C_348, e7C_200, e7C_357, e7C_283, e7C_350]
def e7Kt_208 : Fin 9 → Fin 9 → ℕ := ![e7K_198, e7K_356, e7K_234, e7K_107, e7K_348, e7K_200, e7K_357, e7K_283, e7K_350]
theorem e7ok_208 : CheckData e7C_208 e7K_208 e7P_208 e7G_208 e7Ct_208 e7Kt_208 e7Q_208 e7H_208 := by
  decide +kernel
theorem e7ca_208 : e7cert.CheckAt ⟨208, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_208
def e7Ct_209 : Fin 9 → Mat 9 := ![e7C_108, e7C_323, e7C_116, e7C_357, e7C_149, e7C_211, e7C_107, e7C_358, e7C_265]
def e7Kt_209 : Fin 9 → Fin 9 → ℕ := ![e7K_108, e7K_323, e7K_116, e7K_357, e7K_149, e7K_211, e7K_107, e7K_358, e7K_265]
theorem e7ok_209 : CheckData e7C_209 e7K_209 e7P_209 e7G_209 e7Ct_209 e7Kt_209 e7Q_209 e7H_209 := by
  decide +kernel
theorem e7ca_209 : e7cert.CheckAt ⟨209, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_209
def e7Ct_210 : Fin 9 → Mat 9 := ![e7C_358, e7C_324, e7C_114, e7C_340, e7C_111, e7C_193, e7C_149, e7C_108, e7C_358]
def e7Kt_210 : Fin 9 → Fin 9 → ℕ := ![e7K_358, e7K_324, e7K_114, e7K_340, e7K_111, e7K_193, e7K_149, e7K_108, e7K_358]
theorem e7ok_210 : CheckData e7C_210 e7K_210 e7P_210 e7G_210 e7Ct_210 e7Kt_210 e7Q_210 e7H_210 := by
  decide +kernel
theorem e7ca_210 : e7cert.CheckAt ⟨210, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_210
def e7Ct_211 : Fin 9 → Mat 9 := ![e7C_265, e7C_325, e7C_118, e7C_359, e7C_193, e7C_197, e7C_209, e7C_360, e7C_108]
def e7Kt_211 : Fin 9 → Fin 9 → ℕ := ![e7K_265, e7K_325, e7K_118, e7K_359, e7K_193, e7K_197, e7K_209, e7K_360, e7K_108]
theorem e7ok_211 : CheckData e7C_211 e7K_211 e7P_211 e7G_211 e7Ct_211 e7Kt_211 e7Q_211 e7H_211 := by
  decide +kernel
theorem e7ca_211 : e7cert.CheckAt ⟨211, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_211
def e7Ct_212 : Fin 9 → Mat 9 := ![e7C_172, e7C_109, e7C_217, e7C_168, e7C_361, e7C_202, e7C_280, e7C_262, e7C_139]
def e7Kt_212 : Fin 9 → Fin 9 → ℕ := ![e7K_172, e7K_109, e7K_217, e7K_168, e7K_361, e7K_202, e7K_280, e7K_262, e7K_139]
theorem e7ok_212 : CheckData e7C_212 e7K_212 e7P_212 e7G_212 e7Ct_212 e7Kt_212 e7Q_212 e7H_212 := by
  decide +kernel
theorem e7ca_212 : e7cert.CheckAt ⟨212, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_212
def e7Ct_213 : Fin 9 → Mat 9 := ![e7C_348, e7C_361, e7C_216, e7C_110, e7C_109, e7C_350, e7C_271, e7C_257, e7C_132]
def e7Kt_213 : Fin 9 → Fin 9 → ℕ := ![e7K_348, e7K_361, e7K_216, e7K_110, e7K_109, e7K_350, e7K_271, e7K_257, e7K_132]
theorem e7ok_213 : CheckData e7C_213 e7K_213 e7P_213 e7G_213 e7Ct_213 e7Kt_213 e7Q_213 e7H_213 := by
  decide +kernel
theorem e7ca_213 : e7cert.CheckAt ⟨213, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_213
def e7Ct_214 : Fin 9 → Mat 9 := ![e7C_112, e7C_253, e7C_270, e7C_236, e7C_125, e7C_122, e7C_362, e7C_297, e7C_244]
def e7Kt_214 : Fin 9 → Fin 9 → ℕ := ![e7K_112, e7K_253, e7K_270, e7K_236, e7K_125, e7K_122, e7K_362, e7K_297, e7K_244]
theorem e7ok_214 : CheckData e7C_214 e7K_214 e7P_214 e7G_214 e7Ct_214 e7Kt_214 e7Q_214 e7H_214 := by
  decide +kernel
theorem e7ca_214 : e7cert.CheckAt ⟨214, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_214
def e7Ct_215 : Fin 9 → Mat 9 := ![e7C_235, e7C_254, e7C_363, e7C_112, e7C_128, e7C_122, e7C_364, e7C_311, e7C_244]
def e7Kt_215 : Fin 9 → Fin 9 → ℕ := ![e7K_235, e7K_254, e7K_363, e7K_112, e7K_128, e7K_122, e7K_364, e7K_311, e7K_244]
theorem e7ok_215 : CheckData e7C_215 e7K_215 e7P_215 e7G_215 e7Ct_215 e7Kt_215 e7Q_215 e7H_215 := by
  decide +kernel
theorem e7ca_215 : e7cert.CheckAt ⟨215, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_215
def e7Ct_216 : Fin 9 → Mat 9 := ![e7C_365, e7C_255, e7C_268, e7C_364, e7C_113, e7C_213, e7C_112, e7C_366, e7C_130]
def e7Kt_216 : Fin 9 → Fin 9 → ℕ := ![e7K_365, e7K_255, e7K_268, e7K_364, e7K_113, e7K_213, e7K_112, e7K_366, e7K_130]
theorem e7ok_216 : CheckData e7C_216 e7K_216 e7P_216 e7G_216 e7Ct_216 e7Kt_216 e7Q_216 e7H_216 := by
  decide +kernel
theorem e7ca_216 : e7cert.CheckAt ⟨216, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_216
def e7Ct_217 : Fin 9 → Mat 9 := ![e7C_240, e7C_260, e7C_276, e7C_240, e7C_366, e7C_212, e7C_183, e7C_113, e7C_138]
def e7Kt_217 : Fin 9 → Fin 9 → ℕ := ![e7K_240, e7K_260, e7K_276, e7K_240, e7K_366, e7K_212, e7K_183, e7K_113, e7K_138]
theorem e7ok_217 : CheckData e7C_217 e7K_217 e7P_217 e7G_217 e7Ct_217 e7Kt_217 e7Q_217 e7H_217 := by
  decide +kernel
theorem e7ca_217 : e7cert.CheckAt ⟨217, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_217
def e7Ct_218 : Fin 9 → Mat 9 := ![e7C_114, e7C_116, e7C_147, e7C_226, e7C_114, e7C_367, e7C_358, e7C_317, e7C_226]
def e7Kt_218 : Fin 9 → Fin 9 → ℕ := ![e7K_114, e7K_116, e7K_147, e7K_226, e7K_114, e7K_367, e7K_358, e7K_317, e7K_226]
theorem e7ok_218 : CheckData e7C_218 e7K_218 e7P_218 e7G_218 e7Ct_218 e7Kt_218 e7Q_218 e7H_218 := by
  decide +kernel
theorem e7ca_218 : e7cert.CheckAt ⟨218, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_218
def e7Ct_219 : Fin 9 → Mat 9 := ![e7C_368, e7C_117, e7C_148, e7C_192, e7C_115, e7C_114, e7C_369, e7C_288, e7C_370]
def e7Kt_219 : Fin 9 → Fin 9 → ℕ := ![e7K_368, e7K_117, e7K_148, e7K_192, e7K_115, e7K_114, e7K_369, e7K_288, e7K_370]
theorem e7ok_219 : CheckData e7C_219 e7K_219 e7P_219 e7G_219 e7Ct_219 e7Kt_219 e7Q_219 e7H_219 := by
  decide +kernel
theorem e7ca_219 : e7cert.CheckAt ⟨219, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_219
def e7Ct_220 : Fin 9 → Mat 9 := ![e7C_115, e7C_119, e7C_151, e7C_231, e7C_343, e7C_115, e7C_344, e7C_301, e7C_231]
def e7Kt_220 : Fin 9 → Fin 9 → ℕ := ![e7K_115, e7K_119, e7K_151, e7K_231, e7K_343, e7K_115, e7K_344, e7K_301, e7K_231]
theorem e7ok_220 : CheckData e7C_220 e7K_220 e7P_220 e7G_220 e7Ct_220 e7Kt_220 e7Q_220 e7H_220 := by
  decide +kernel
theorem e7ca_220 : e7cert.CheckAt ⟨220, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_220
def e7Ct_221 : Fin 9 → Mat 9 := ![e7C_344, e7C_120, e7C_152, e7C_194, e7C_369, e7C_205, e7C_115, e7C_371, e7C_372]
def e7Kt_221 : Fin 9 → Fin 9 → ℕ := ![e7K_344, e7K_120, e7K_152, e7K_194, e7K_369, e7K_205, e7K_115, e7K_371, e7K_372]
theorem e7ok_221 : CheckData e7C_221 e7K_221 e7P_221 e7G_221 e7Ct_221 e7Kt_221 e7Q_221 e7H_221 := by
  decide +kernel
theorem e7ca_221 : e7cert.CheckAt ⟨221, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_221
def e7Ct_222 : Fin 9 → Mat 9 := ![e7C_223, e7C_367, e7C_122, e7C_373, e7C_270, e7C_116, e7C_374, e7C_316, e7C_375]
def e7Kt_222 : Fin 9 → Fin 9 → ℕ := ![e7K_223, e7K_367, e7K_122, e7K_373, e7K_270, e7K_116, e7K_374, e7K_316, e7K_375]
theorem e7ok_222 : CheckData e7C_222 e7K_222 e7P_222 e7G_222 e7Ct_222 e7Kt_222 e7Q_222 e7H_222 := by
  decide +kernel
theorem e7ca_222 : e7cert.CheckAt ⟨222, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_222
def e7Ct_223 : Fin 9 → Mat 9 := ![e7C_117, e7C_368, e7C_123, e7C_337, e7C_228, e7C_222, e7C_376, e7C_285, e7C_377]
def e7Kt_223 : Fin 9 → Fin 9 → ℕ := ![e7K_117, e7K_368, e7K_123, e7K_337, e7K_228, e7K_222, e7K_376, e7K_285, e7K_377]
theorem e7ok_223 : CheckData e7C_223 e7K_223 e7P_223 e7G_223 e7Ct_223 e7Kt_223 e7Q_223 e7H_223 := by
  decide +kernel
theorem e7ca_223 : e7cert.CheckAt ⟨223, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_223
def e7Ct_224 : Fin 9 → Mat 9 := ![e7C_376, e7C_369, e7C_117, e7C_199, e7C_120, e7C_199, e7C_117, e7C_369, e7C_378]
def e7Kt_224 : Fin 9 → Fin 9 → ℕ := ![e7K_376, e7K_369, e7K_117, e7K_199, e7K_120, e7K_199, e7K_117, e7K_369, e7K_378]
theorem e7ok_224 : CheckData e7C_224 e7K_224 e7P_224 e7G_224 e7Ct_224 e7Kt_224 e7Q_224 e7H_224 := by
  decide +kernel
theorem e7ca_224 : e7cert.CheckAt ⟨224, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_224

theorem e7chunk8 : ∀ (i : ℕ) (h : i < 506), 200 ≤ i → i < 225 → e7cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e7ca_200, e7ca_201, e7ca_202, e7ca_203, e7ca_204, e7ca_205, e7ca_206, e7ca_207, e7ca_208, e7ca_209, e7ca_210, e7ca_211, e7ca_212, e7ca_213, e7ca_214, e7ca_215, e7ca_216, e7ca_217, e7ca_218, e7ca_219, e7ca_220, e7ca_221, e7ca_222, e7ca_223, e7ca_224]

end QuiverMutation.COQ3
