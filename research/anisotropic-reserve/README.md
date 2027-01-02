# Reserva anisotrópica e diagnóstico da décima direção

Sobre #350. A positividade H10/K10 **não** está demonstrada. Este módulo
formaliza um critério de memória mais fino e mede o gargalo informacional
antes de tentar uma nova prova da fonte.

## Teoremas (Memory.lean)

- share: dado gasto relativo q_i>0 para cada reserva w_i>0, e fração
  q_new da nova diagonal C destinada aos cruzamentos, a viabilidade da
  desigualdade direcional é equivalente a Σ u_i²/(q_i w_i) ≤ q_new C.
  Para retenção, usar q_i e q_new em (0,1). O certificado do #350 é o caso
  q_i=q_new. A condição é para o majorante, não necessária para a forma exata.
- normalized_congruence: a razão normalizada é invariante por mudança
  diagonal de coordenadas NÃO NULA se a métrica do piso também for
  transportada; u_i -> a_i b u_i, w_i -> a_i² w_i, C -> b² C.
  Isto não vale automaticamente se o piso escalar for reinstalado após
  uma mudança de normalização.
- prod_sub_ge, history, history_floor: cada direção histórica tem seu
  próprio produto de sobrevivência. Se a soma de seus gastos relativos
  futuros é ≤1-e, sua reserva se mantém ≥e vezes a reserva inicial. Para
  perdas somáveis e estritamente menores que um, separar um prefixo
  finito e aplicar a desigualdade à cauda. Não se exige que a soma dos
  máximos de gastos de todas as direções convirja. Não há demonstração
  de que a fonte satisfaz estas condições em todas as ordens.
- last_coefficient: perturbar apenas a última coordenada do coeficiente
  fonte altera afimmente o último momento; não altera o prefixo.
- sensitivity_contract: a contração do vetor de sensibilidade com todos
  os cruzamentos de cada variável primitiva deve preceder a leitura
  intervalar. A forma linear é exata. O resto não linear deve ser
  controlado à parte, como no #349.

## Experimento racional, NÃO certificado Lean para H10/K10

Reutilizamos as nove colunas antigas EXATAS, sem mudar a base antiga,
e a alocação protegida do #350 (91% H, 72% K). Calculamos a nova coluna
ortogonal ao prefixo no ponto de referência, com arredondamento racional
de 35 casas. A extensão usa o mesmo logaritmo formal da característica.
O #eval ThetaEval.lean recupera as caixas tabuladas 38 e 40; sua saída
está em theta-eval.txt. Ainda falta provar as respectivas inclusões no
kernel. Os demais dados são lidos dos módulos históricos do repositório.

A primeira rota usa arredondamento exterior dos novos c19,c20 para
uma malha de 10^-60 com c0..18 históricos. Há uma testemunha exata
negativa em cada setor alterando SÓ o último coeficiente da caixa,
mantidos os anteriores no ponto médio. Valor da nova coluna H
-11.636286..., K -14.762723... (ver diagnostic.txt).
A caixa é informacionalmente insuficiente: esse ponto não precisa
pertencer à fonte material verdadeira.

Remover o arredondamento de c19,c20 não basta. Mesmo remover a divisão
arredondada de c17..20 não torna a caixa independente K suficiente.
Recompomos então c0..20 simultaneamente de T0,T2,...,T40, com

    c0=1/2-T0/4
    c_j=(-1)^j [4(2j)(2j-1)T_(2j-2)-T_(2j)]/(4(2j)!), j>=1.

Para cada par de colunas, primeiro contraímos a sensibilidade completa
em cada coeficiente c_j, e depois todas as incidências de cada T_p.
Usamos frações exatas para as contrações; o resto não linear recebe
intervalos exteriores de 100 casas, sem supor que seja positivo.
As caixas dos T são ainda independentes entre si. O vértice racional
negativo K agora é -2.64242754... e respeita a transformação linear
compartilhada, mas NÃO necessariamente a relação integral comum dos T.
A rota não constitui síntese nativa C3 HH+HT+TH+TT; é uma leitura
correlacionada da mesma fonte theta completada. Não se deve interpretar
o vértice como contraexemplo à positividade verdadeira.

## Metas condicionais para o planejador de precisão

Encolhemos HIPOTETICAMENTE as caixas primitivas em torno dos pontos
médios existentes, sem afirmar que contenham a fonte. Para as metas
somente, ampliamos a nova coluna H por 10 para acomodar o piso fixo;
a coluna K e todas as antigas permanecem. Com Q=Σ u_i²/w_i, Γ=Q/(c_inf-m):

| Metas | Γ H | Γ K |
|---|---:|---:|
| todas por 8 | 0.00778910 | sem excedente |
| todas por 16 | 0.00182465 | 0.09689743 |
| todas por 32 | 0.00044224 | 0.01427984 |
| só 12 momentos, T12 até T34, por 16 | 0.00187398 | 0.15538860 |

A última seleção foi feita olhando as sensibilidades, não provada ótima.
O experimento racional verifica Γ<0.002 H e Γ<0.156 K no cenário
seletivo. Assim, se novas caixas com essas inclusões forem rigorosamente
obtidas, o critério direcional seria aplicável nessa normalização.
Não afirmamos que a fonte pertença às caixas encolhidas. O ganho
de precisão deve ser certificado pela integração ou por uma nova
representação do erro compartilhado, preservando interior e bordos.

## Reprodução

Na HEX, executamos com Lean 4.32.0, ambiente Mathlib do CSA e caches dos
PRs precedentes. Para os teoremas gerais:

    cd CSA
    lake env lean -DwarningAsError=true ABS_PATH/Memory.lean

Os sete relatórios usam somente propext, Classical.choice, Quot.sound.
Para o diagnóstico, a partir do checkout GoN:

    python3 research/anisotropic-reserve/ten_diagnostic.py

Para reproduzir theta-eval.txt, use o LEAN_PATH da verificação do #349,
incluindo NineSource.olean, e execute ThetaEval.lean. A avaliação
tabulada não é uma prova de inclusão para os dois novos momentos.
Nenhum merge, nenhum certificado all-order, sem verificação C3 independente.
