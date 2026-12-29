(.sail + [.constants[][0]] | join("\n")) as $sail |
(.enum + "\n" + ([.constants[]|.[2]+"\n\n"+(.[3]|sub("=zgsz31;";" = zgsz31;"))+
        "\nlet_end_345: ;\n}\n"]|join(""))) as $head |
reduce .helpers[] as $row ({code:$head,spans:{}};
    ($row[1]|sub("64-4";"64 - 4")) as $body |
    (.code|length) as $lo |
    .spans[$row[0]]=[$lo,($lo+($body|length))] |
    .code+=$body+"\n") |
[$sail,.code,.spans]
