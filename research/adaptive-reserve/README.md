# Alocação adaptativa da reserva de Schur

Extensão do GoN #349, commit f44d44c. Trabalhamos nas coordenadas de teste da passagem 8 → 9. Mantemos os pisos 0,3801 e 0,1001. Os resultados de otimização se referem à desigualdade suficiente com as caixas do #349. A forma exata pode admitir reservas maiores.

## Dois objetivos

Escreva C = c inferior − m, u_i = majorante de |v_i| após a síntese, w_i = reserva antiga e z_i = w_i − k_i. A nova reserva η é limitada por C − Σ u_i²/z_i. Para maximizar Σ k_i + η usamos toda a folga. Com mínimo antigo l_i e mínimo novo L, defina b_i = w_i − l_i > 0 e exija 0 < z_i ≤ b_i. Assumimos u_i > 0, verificado nas caixas. Para cruzamento exatamente nulo pode-se separar a direção antes da divisão e preservar tudo. Sob a restrição estrita z_i > 0 esse caso pode dar apenas supremo.

1. **Maior soma.** Minimize Σ(z_i + u_i²/z_i). O mínimo por coordenada é z_i = min(u_i,b_i). Se a nova reserva alcança L, o plano é ótimo. A prova em Planner.lean usa `clip` e `optimal`. Sem mínimos, o plano pode esgotar uma direção antiga.
2. **Restrição nova ativa.** Se Σ u_i²/b_i > C − L, nenhum plano serve. Caso contrário, se o plano anterior viola L, aumente a ≥ 1 até Σ u_i²/min(a u_i,b_i) = C − L. A soma é contínua, não crescente e atinge o mínimo quando todas as coordenadas saturam. `binding` prova a otimalidade dado esse multiplicador, ponderando o custo quadrático por a². A existência por continuidade é argumento no texto.
3. **Maior fração comum.** Para 0 ≤ ρ < 1, imponha l_i = ρ w_i e L = ρ C. Com q = 1 − ρ, `share` prova que existe plano se e somente se Σ u_i²/w_i ≤ q² C. De fato o menor custo usa z_i = q w_i. Para C > 0 e custo inicial entre zero e C, o limiar é 1 − √(Σ(u_i²/w_i)/C). Essa fração é relativa às reservas disponíveis acima do piso.

## Aplicação às caixas do #349

NinthPlanner.lean importa NineMargin e reaproveita sua estimativa por linhas. `plan_check` verifica gastos positivos e mínimos preservados, `ninth_planned` aplica os três planos à forma real para todo x e t. `exhausted` verifica os zeros do ótimo livre, `upper_check` testa limites superiores da fração comum. A combinação da otimização abstrata com os dados racionais é descrita aqui. Os totais abaixo são diagnósticos de compare.py, com frações exatas e impressão arredondada.

| Plano | H soma | K soma | H η | K η |
|---|---:|---:|---:|---:|
| Metade do #349 | 17,25695 | 9,57335 | 1,34564 | 3,10350 |
| 0 · Soma livre | 34,49193 | 18,58100 | 2,67128 | 5,70307 |
| 1 · Soma protegida (91% H, 72% K) | 34,30529 | 17,44395 | 2,48422 | 4,56601 |
| 2 · Fração comum (91,70% H, 73,19% K) | 31,64972 | 14,01423 | 2,46837 | 4,54367 |

O plano 0 zera a oitava reserva H e a sétima K (numeração a partir de 1). O plano 1 escolhe os mínimos para ilustrar o compromisso, sem alegar que esses mínimos são ideais para a décima dimensão. O plano 2 fica a menos de 0,01 ponto percentual do ótimo comum em cada setor. Os limites superiores estritos são 91,71% e 73,20%. As constantes dependem da base. A sustentabilidade em profundidade requer controlar a sequência de custos. Para uma direção já existente, uma garantia por produto de frações positivas permanece estritamente positiva se a soma das perdas relativas for finita. Repetir uma fração fixa abaixo de um não fornece essa garantia.

## Verificação dirigida na HEX

A partir da raiz deste checkout, com o ambiente Lean 4.32.0 do #349 e saídas já compiladas dos PRs #345 a #349, execute

    bash research/adaptive-reserve/check.sh CSA GON_CACHE CSA_CARRIER OUT_349 OUT_347 OUT_346 OUT_345

OUT_349 contém NineMargin.olean. O #348 não é importado diretamente. O script verifica os dois módulos com avisos como erros, audita os axiomas e executa compare.py. A reprodução dos certificados anteriores segue os respectivos PRs. Não há certificado de H10/K10 neste módulo.
